"""Generate installed runs for the nominal F9 reconstruction keys."""

from copy import deepcopy
from fractions import Fraction
from itertools import count, islice
import json
from math import isqrt
from pathlib import Path

from check_f8_installed import conserved, fields, indexed_mesh, patch, word
from check_f9_boundary_routes import case_for
from check_f9_periodic_first_order import GRADINGS
from check_f9_periodic_reconstruction import name_for
from f9_affine_campaign import FAMILIES, SCHEDULES, build, noncontact_copy_owner

BRANCH_FAMILY = {branch: family for family, branches in FAMILIES.items()
                 for branch in branches if branch != 'symmetry'}


def cases(keys, product, *, start=0, stride=1):
    rows = ((key, key.split('.')) for key in sorted(keys))
    primary = ((key, row) for key, row in rows
               if row[3] not in {'symmetry', 'subsonic-outflow', 'supersonic-outflow'})
    for key, row in islice(primary, start, None, stride):
        _, geo, _, branch, _, scheme, limiter, correction, speed, integrator, schedule, profile = row
        if geo.startswith('periodic-'):
            name = name_for(geo,(scheme,limiter),correction,speed,integrator,schedule)
            case = json.loads((product/'share/cfdlean/f9'/f'{name}.json').read_bytes())
            case['evidence']['kind'] = profile
            yield case, {key}
            continue

        family = BRANCH_FAMILY[branch]
        if geo.startswith('indexed-'):
            base = geo.rsplit('-',1)[1]
            _, case = build(f'{base}.uniform.identity.ordered', scheme, limiter, correction,
                            speed, integrator, schedule, profile, family)
            if family=='copy-owner':
                noncontact_copy_owner(case)
            branches = FAMILIES[family]
        else:
            assert geo in ('bounded-1d','bounded-1d-graded')
            case = case_for(1,family if family!='far-field' else 'subsonic',correction,scheme)
            if correction != "blend-reconstruction":
                case["initial_condition"]["fields"]["rho"] = "1+sin(2*pi*x)/64"
            if geo.endswith('-graded'):
                case["mesh"]["grading"] = GRADINGS['periodic-line-graded']
            if family=='subsonic':
                case['boundary_condition']['patches'][1] = patch('east','open',fields(None,1,None))
            if family=='far-field':
                case['boundary_condition']['patches'] = [
                    patch(x['name'],'far-field',fields(1,1,[1/4]))
                    for x in case['boundary_condition']['patches']]
            scheme_data = {'reconstruction':scheme}
            if scheme=='muscl':
                scheme_data['limiter'] = limiter
            if correction!='legacy':
                scheme_data['correction'] = correction
            if speed!='legacy':
                scheme_data['rusanov_speed'] = speed
            case['scheme'] = scheme_data
            case['time'] = SCHEDULES[schedule] | {'integrator':integrator}
            case['evidence']['kind'] = profile
            branches = FAMILIES[family] if family in ('pressure','reflected') else FAMILIES[family]-{'symmetry'}
        yield case, {'.'.join(row[:3]+[branch]+row[4:]) for branch in branches}


def short_stencil(case, geometry):
    reduced = deepcopy(case)
    weno = case["scheme"]["reconstruction"] == "weno-js5"
    counts = 4 if weno else 1
    mesh = reduced["mesh"]
    if isinstance(mesh["cells"], int):
        mesh["cells"] = counts
        if mesh.get("grading", {}).get("kind") == "widths":
            mesh["grading"]["values"] = [1] if counts == 1 else [1/8,1/8,1/4,1/2]
    else:
        indices = indexed_mesh((counts,counts), (("0","1"),("0","1")),
                               shear="1/4" if geometry.endswith("sheared") else "0")
        reduced["mesh"] = indices
        reduced["initial_condition"]["words"] = reduced["initial_condition"]["words"][:counts**2]
        for face in indices["faces"]:
            face.pop("center", None)
        if geometry.startswith("indexed-copy-owner"):
            for face in indices["boundaries"]:
                face.pop("center", None)
    if geometry.startswith("periodic"):
        if weno:
            return reduced, "insufficient-periodic-weno-cells"
        if case["schema_version"] == 2:
            return reduced, "$.mesh.cells: must be an integer >= 2"
        return reduced, "insufficient-periodic-line-cells"
    if weno:
        return reduced, "invalid-bounded-weno-line"
    if case["schema_version"] == 1 and case["scheme"].get("limiter") == "barth-jespersen":
        return reduced, "invalid-geometric-line"
    return reduced, "invalid-bounded-muscl-line"


def inadmissible_reconstruction(case):
    damaged = deepcopy(case)
    dimension = case["schema_version"]
    mesh = case["mesh"]
    n = mesh["cells"] if isinstance(mesh["cells"],int) else isqrt(len(mesh["cells"]))
    middle = n//2
    # Positive mean pressures with rising momentum and flat energy to the left of the central cell.
    # A nonzero componentwise momentum slope can then produce a negative reconstructed pressure.
    if "boundary_condition" not in case:
        widths = list(map(Fraction,mesh.get("grading",{}).get("values",[Fraction(1,n)]*n)))
        left,right = [sum(widths[:j]) for j in (middle,middle+1)]
        x = "x" if dimension == 1 else f"(x-({Fraction(mesh.get('shear',0))})*y)"
        vel = f"if {x} < ({left}) then -1 else if {x} < ({right}) then 1 else 3"
        damaged["initial_condition"] = {"density":"1", "pressure":"1/1024",
            "velocity":vel if dimension==1 else [vel,"0"], "sampling":{"kind":"center"}}
    else:
        def words(column):
            u = -1 if column < middle else 1 if column == middle else 3
            velocity = [u] if dimension == 1 else [u,0]
            return list(map(word,conserved(1,velocity,1/1024,case["model"]["gamma"])))

        damaged["initial_condition"] = {"words":[words(i) for _ in range(n if dimension==2 else 1) for i in range(n)]}
    return damaged


def check_nominal_alias(run, legacy_run):
    for key in ("mesh_sha256","initial_words","final_words","t_final_word"):
        assert legacy_run[key]==run[key], key
    for now,prior in zip(run["steps"],legacy_run["steps"],strict=True):
        for key in ("time_word","dt_word","next_time_word"):
            assert now[key]==prior[key], key
        for visit,other in zip(now["stages"],prior["stages"],strict=True):
            for key in ("time_word","input_words","output_words","column_samples","row_samples"):
                assert visit.get(key)==other.get(key), key
            for group in ("interior","boundary"):
                for face,reference in zip(visit.get(group,[]),other.get(group,[]),strict=True):
                    assert face["transfer_words"]==reference["transfer_words"]


def verify_case(install, target, case, expected, *, assigned=False, witness_role=None, refusal_witness=None,
                activity_producer=None, capture_refusal=None):
    from check_f9_affine_open import batch_evidence, replay_full_receipt
    from check_f9_compact import digest
    from check_f9_installed import canonical, decoded, digest_path, invoke
    from check_f9_blend import inspect as inspect_blend
    from check_f9_epo import inspect as inspect_epo
    from check_f9_muscl_closure import check_closure
    from check_f9_periodic_plane_samples import check_endpoints as plane_endpoints, check_geometry
    from check_f9_periodic_reconstruction import check_endpoints as line_endpoints
    from check_f9_reconstruction_blend import check_trace, high_transfer_branches, require_mutation_refusal
    from check_f9_schedule_routes import check_clocks
    from f9_affine_campaign import check_boundary_sites
    from f9_executed_keys import executed_keys
    from f9_bounded_weno_oracle import check_bounded_weno

    dimension = case['schema_version']
    binary = install/'bin'/f'fv{dimension}d'
    profile = case['evidence']['kind']
    path = target/'case.json'
    path.write_bytes(canonical(case))
    output = target/'run'
    opts = ('--f9-spatial',) if profile=='f9-spatial-v1' else ()
    assert invoke(binary,target,path,*opts,'--output',output,capture_refusal=capture_refusal)['status']=='complete'
    ordinary_status = target/"case-replay.json" if (witness_role or refusal_witness) and profile == "f9-stage-v1" else None
    native, full = replay_full_receipt(binary, target, path, output, profile, ordinary_status=ordinary_status)
    run = full['run']
    assert native['kind']==profile
    assert native['trace_sha256']==digest(native['run'])
    assert run['case_sha256']==digest_path(path)
    assert run['executable_sha256']==digest_path(binary)
    keys = {key.rsplit('.',1)[0]+'.'+profile for key in executed_keys(case,full,decoded)}
    assert (expected <= keys if assigned else keys == expected),(keys,expected)
    check_clocks(case,run,check_exterior=False)
    periodic = run.get("boundary_mode") == "periodic"
    if periodic and dimension == 2:
        from fractions import Fraction
        n = case["mesh"]["cells"]
        assert list(map(Fraction,run["reference_volumes"])) == [Fraction(1,n*n)]*(n*n)
        check_geometry(case,run)
    changed = False
    correction = run["correction"]
    order = run["reconstruction"]
    for step in run['steps']:
        for stage in step['stages']:
            if stage["kind"]=="forward":
                check_boundary_sites(case,stage)
                if periodic:
                    endpoints = line_endpoints if dimension == 1 else plane_endpoints
                    changed |= endpoints(case,run,stage)
                elif order=="weno-js5":
                    changed |= check_bounded_weno(case,run,stage)
    if not periodic and order=="muscl":
        check_closure(run)
        from f9_muscl_activity import has_muscl_slope
        changed = any(has_muscl_slope(visit) for step in run["steps"] for visit in step["stages"]
                      if visit["kind"] == "forward")
    if refusal_witness:
        from f9_refusal_witness import check_positive_data
        check_positive_data(refusal_witness, case, run)
        if refusal_witness["recipe"] == "plane-open-transverse-separated-mc":
            assert changed, "positive refusal witness did not exercise a MUSCL slope"
    checks = {"stage-clock","mean-and-face-polynomial","realized-transfer"}
    if changed:
        checks.add("effective-slope" if order=="muscl" else "interior-sample")
    if correction == "blend-reconstruction":
        assert check_trace(case,full)>0
        if witness_role is None:
            active = high_transfer_branches(full)
            assert {key.split(".")[3] for key in expected} <= active, "a required branch has no high-order visit"
        else:
            from f9_muscl_activity import check_activity
            check_activity(witness_role, case, full, expected, producer=activity_producer)
        checks.update({"shared-face-factor","reconstruction-moment-budget","paired-entropy-transfer",
                       "actual-probe-prefix","rounded-tableau-ledger"})
    elif correction == "epo":
        factors = inspect_epo(case,run)
        if any(0 < q < 1 for q in factors):
            checks.add("active-radial-factor")
    elif correction == "blend":
        factors,_ = inspect_blend(case,full)
        assert factors
        checks.update({"shared-face-factor","simultaneous-cell-budget"})
    if correction == "check":
        legacy_case = deepcopy(case)
        del legacy_case["scheme"]["correction"]
        legacy_path = target/"unchecked.json"
        legacy_path.write_bytes(canonical(legacy_case))
        legacy_output = target/"unchecked"
        assert invoke(binary,target,legacy_path,*opts,"--output",legacy_output)["status"]=="complete"
        legacy_status = target/"unchecked-replay.json" if refusal_witness and profile == "f9-stage-v1" else None
        _,legacy_full = replay_full_receipt(binary,target,legacy_path,legacy_output,profile,
                                           ordinary_status=legacy_status)
        legacy_run = legacy_full["run"]
        assert legacy_run["executable_sha256"]==run["executable_sha256"]
        assert legacy_run["case_sha256"]==digest_path(legacy_path)
        check_nominal_alias(run,legacy_run)
        checks.add("historic-check-word-parity")
        invalid_path = target/"inadmissible-raw.json"
        invalid_path.write_bytes(canonical(inadmissible_reconstruction(case)))
        invalid_output = target/"inadmissible-raw"
        refusal = invoke(binary,target,invalid_path,*opts,"--output",invalid_output,status=2)
        assert refusal["reason"].endswith(": inadmissible-columns-sample") and (
            refusal["step"],refusal["fe_label"]) == (0,0), refusal
        assert not invalid_output.exists()
        (target/"inadmissible-raw-result.json").write_bytes(canonical(refusal | {
            "case_sha256":digest_path(invalid_path), "executable_sha256":digest_path(binary)}))
        checks.add("raw-euler-check-refuses")
    if profile != "f9-spatial-v1":
        tampered = deepcopy(native)
        stage = tampered["run"]["steps"][0]["stages"][0]
        clock = int(stage["time_word"])
        stage["time_word"] = str(clock ^ 1)
        refusal = require_mutation_refusal(binary,target,path,output,tampered)
        if refusal_witness:
            (target/"clock-mutation-result.json").write_bytes(canonical(refusal | {
                "case_sha256":digest_path(path), "executable_sha256":digest_path(binary)}))
        checks.add("changed-trace-word")
    if profile == "f9-stage-v1":
        geometry, = {key.split(".")[1] for key in expected}
        config, reason = short_stencil(case,geometry)
        short_path = target/"short-stencil.json"
        short_path.write_bytes(canonical(config))
        short_output = target/"short-stencil"
        refusal = invoke(binary,target,short_path,"--output",short_output,status=2)
        assert refusal["reason"]==reason and (refusal["step"],refusal["fe_label"])==(0,0), refusal
        assert not short_output.exists()
        (target/"short-stencil-result.json").write_bytes(canonical(refusal | {
            "case_sha256":digest_path(short_path), "executable_sha256":digest_path(binary)}))
        checks.add("insufficient-stencil")
    if profile == "f9-stage-v1" and order == "weno-js5":
        tampered = deepcopy(native)
        stage = tampered["run"]["steps"][0]["stages"][0]
        columns = stage.get("raw_column_samples",stage["column_samples"])
        node = columns[0][0]["middle_words"]
        node[0] = word(2*decoded(node[0]))
        refusal = require_mutation_refusal(binary,target,path,output,tampered)
        if refusal_witness:
            (target/"moment-mutation-result.json").write_bytes(canonical(refusal | {
                "case_sha256":digest_path(path), "executable_sha256":digest_path(binary)}))
        checks.add("bad-moment")
    if witness_role == "companion":
        from f9_muscl_activity import check_pair_mutations
        checks.update(check_pair_mutations(binary, target, path, output, native, full, expected,
                                           producer=activity_producer))
    evidence = batch_evidence(target, path, profile)
    if ordinary_status is not None:
        evidence["replay_status_sha256"] = digest_path(ordinary_status)
    return {'selectors': sorted(keys), 'trace_sha256': native['trace_sha256'],
            'case_sha256': run['case_sha256'], 'executable_sha256': run['executable_sha256'],
            'controls':sorted(checks)} | evidence


def main():
    from argparse import ArgumentParser
    from subprocess import TimeoutExpired
    from tempfile import TemporaryDirectory
    import tarfile

    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--install',type=Path,required=True)
    parser.add_argument('--keys',type=Path,required=True)
    parser.add_argument('--receipts',type=Path,required=True)
    parser.add_argument('--shard-count',type=int,required=True)
    parser.add_argument('--shard-index',type=int,required=True)
    parser.add_argument('--batch-owns-muscl-pairs', action='store_true')
    parser.add_argument('--batch-owns-refusal-pairs', action='store_true')
    args = parser.parse_args()
    if not 0 <= args.shard_index < args.shard_count:
        parser.error('shard index must be in range')
    install,receipts = args.install.resolve(),args.receipts.resolve()
    refused = {}
    if args.batch_owns_refusal_pairs:
        from check_f9_installed import ROOT, canonical
        from f9_refusal_witness import registry
        refused = {tuple(row["keys"]): identity for identity, row in registry(ROOT).items()}
    rows = cases(json.loads(args.keys.read_bytes()), install, start=args.shard_index, stride=args.shard_count)
    failures = 0
    executed = 0
    receipts.mkdir(exist_ok=True,parents=True)
    with ((receipts/'coverage.jsonl').open('w') as stream,
          tarfile.open(receipts/'native-runs.tar.gz','w:gz',compresslevel=3) as archive):
        for index,(case,expected) in zip(count(args.shard_index, args.shard_count), rows):
            identity = refused.get(tuple(sorted(expected)))
            if identity is not None:
                from hashlib import sha256
                if sha256(canonical(case)).hexdigest() != identity:
                    raise ValueError("nominal refusal redirect uses a different original datum")
                continue
            if args.batch_owns_muscl_pairs:
                from f9_muscl_activity import eligible
                if eligible(case):
                    continue
            with TemporaryDirectory(dir=receipts) as scratch:
                try:
                    record = verify_case(install,Path(scratch),case,expected)
                except (AssertionError,ValueError,TimeoutError,TimeoutExpired) as error:
                    record = {'selectors': [], 'error': f'{type(error).__name__}: {error}'}
                    failures += 1
                archive.add(scratch,arcname=f'case-{index}')
            executed += 1
            print(json.dumps(record | {'declared':sorted(expected),'dimension':case['schema_version'],
                                      'index':index}),file=stream,flush=True)
    from check_f9_installed import canonical, digest_path
    stored = {name:digest_path(receipts/name) for name in ("coverage.jsonl","native-runs.tar.gz")}
    (receipts/"artifact-sha256.json").write_bytes(canonical(stored))
    if not executed or failures:
        raise SystemExit(f'{failures} nominal cases remain open out of {executed} executed')


if __name__=='__main__':
    main()
