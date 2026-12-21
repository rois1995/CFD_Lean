"""Generate installed runs for the nominal F9 reconstruction keys."""

import json
from pathlib import Path

from check_f8_installed import fields, patch
from check_f9_boundary_routes import case_for
from check_f9_periodic_first_order import GRADINGS
from check_f9_periodic_reconstruction import name_for
from f9_affine_campaign import FAMILIES, SCHEDULES, build

BRANCH_FAMILY = {branch: family for family, branches in FAMILIES.items()
                 for branch in branches if branch != 'symmetry'}


def cases(keys, product):
    for key in sorted(keys):
        _, geo, _, branch, _, scheme, limiter, correction, speed, integrator, schedule, profile = key.split('.')
        if branch in {'symmetry', 'subsonic-outflow', 'supersonic-outflow'}:
            continue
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
            branches = FAMILIES[family]
        else:
            assert geo in ('bounded-1d','bounded-1d-graded')
            case = case_for(1,family if family!='far-field' else 'subsonic',correction,scheme)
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
        row = key.split('.')
        yield case, {'.'.join(row[:3]+[branch]+row[4:]) for branch in branches}


def verify_case(install, target, case, expected):
    from check_f9_affine_open import full_receipt
    from check_f9_compact import digest
    from check_f9_installed import canonical, decoded, digest_path, invoke
    from check_f9_periodic_plane_samples import check_endpoints as plane_endpoints, check_geometry
    from check_f9_periodic_reconstruction import check_endpoints as line_endpoints
    from check_f9_reconstruction_blend import check_trace
    from check_f9_schedule_routes import check_clocks
    from f9_affine_campaign import check_boundary_sites
    from f9_executed_keys import executed_keys

    dimension = case['schema_version']
    binary = install/'bin'/f'fv{dimension}d'
    profile = case['evidence']['kind']
    path = target/'case.json'
    path.write_bytes(canonical(case))
    output = target/'run'
    opts = ('--f9-spatial',) if profile=='f9-spatial-v1' else ()
    assert invoke(binary,target,path,*opts,'--output',output)['status']=='complete'
    assert invoke(binary,target,path,'--f9-verify',output)['status']=='verified'
    native, full = full_receipt(binary,target,path,output)
    run = full['run']
    assert native['kind']==profile
    assert native['trace_sha256']==digest(native['run'])
    assert run['case_sha256']==digest_path(path)
    assert run['executable_sha256']==digest_path(binary)
    keys = {key.rsplit('.',1)[0]+'.'+profile for key in executed_keys(case,full,decoded)}
    assert keys==expected,(keys,expected)
    check_clocks(case,run,check_exterior=False)
    periodic = run.get("boundary_mode") == "periodic"
    if periodic and dimension == 2:
        from fractions import Fraction
        n = case["mesh"]["cells"]
        assert list(map(Fraction,run["reference_volumes"])) == [Fraction(1,n*n)]*(n*n)
        check_geometry(case,run)
    changed = False
    for step in run['steps']:
        for stage in step['stages']:
            if stage["kind"]=="forward":
                check_boundary_sites(case,stage)
                if periodic:
                    endpoints = line_endpoints if dimension == 1 else plane_endpoints
                    changed |= endpoints(case,run,stage)
    assert changed or not periodic
    assert check_trace(case,full)>0
    return {'selectors': sorted(keys), 'trace_sha256': native['trace_sha256'],
            'case_sha256': run['case_sha256'], 'executable_sha256': run['executable_sha256']}


def main():
    from argparse import ArgumentParser
    from itertools import islice
    from subprocess import TimeoutExpired
    from tempfile import TemporaryDirectory
    import tarfile

    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--install',type=Path,required=True)
    parser.add_argument('--keys',type=Path,required=True)
    parser.add_argument('--receipts',type=Path,required=True)
    parser.add_argument('--shard-count',type=int,required=True)
    parser.add_argument('--shard-index',type=int,required=True)
    args = parser.parse_args()
    if not 0 <= args.shard_index < args.shard_count:
        parser.error('shard index must be in range')
    install,receipts = args.install.resolve(),args.receipts.resolve()
    rows = cases(json.loads(args.keys.read_bytes()),install)
    failures = 0
    count = 0
    receipts.mkdir(exist_ok=True,parents=True)
    with ((receipts/'coverage.jsonl').open('w') as stream,
          tarfile.open(receipts/'native-runs.tar.gz','w:gz',compresslevel=3) as archive):
        for index,(case,expected) in islice(enumerate(rows),args.shard_index,None,args.shard_count):
            with TemporaryDirectory(dir=receipts) as scratch:
                try:
                    record = verify_case(install,Path(scratch),case,expected)
                except (AssertionError,ValueError,TimeoutError,TimeoutExpired) as error:
                    record = {'selectors': [], 'error': f'{type(error).__name__}: {error}'}
                    failures += 1
                archive.add(scratch,arcname=f'case-{index}')
            count += 1
            print(json.dumps(record | {'declared':sorted(expected),'dimension':case['schema_version'],
                                      'index':index}),file=stream,flush=True)
    if not count or failures:
        raise SystemExit(f'{failures} nominal cases remain open out of {count} executed')


if __name__=='__main__':
    main()
