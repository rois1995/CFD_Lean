"""Compare installed ordinary and compact Euler visits, including the expanded form."""

import hashlib
import json
from itertools import product
from time import monotonic

from check_f8_installed import word
from check_f9_installed import canonical, decoded, digest_path, invoke
from f9_executed_keys import executed_keys


KIND = "f9-stage-compact-v1"
GRADED_BJ_EXPANSION = "f9-reconstructed-periodic-line-graded-muscl-barth-jespersen-epo-legacy-ssprk3-fixed-dt"
OVERLAP = (
    "f9-blend-muscl-sheared", "f9-bc-1d-pressure-blend-muscl",
    "f9-first-order-periodic-cartesian-endpoints-ssprk2-cfl-adaptive-final",
    "f9-first-order-periodic-line-equal-widths-greedy-ssprk2-cfl-adaptive-final",
    "f9-clock-1d-weno-js5-ssprk3-cfl-fixed-final", "f9-clock-2d-weno-js5-ssprk3-cfl-fixed-final",
    "f9-bc-1d-subsonic-epo-muscl", "f9-bc-2d-supersonic-epo-muscl",
    "f9-first-order-periodic-line-graded-wave-bound-fe-cfl-fixed-steps",
    "f9-first-order-periodic-sheared-greedy-fe-cfl-fixed-steps",
    "f9-barth-jespersen-periodic-line-raw", "f9-barth-jespersen-periodic-line-equal-widths-blend",
    GRADED_BJ_EXPANSION,
    "f9-bc-1d-supersonic-blend-muscl", "f9-indexed-copy-owner",
    "f9-muscl-closure-line-barth-jespersen-blend", "f9-bc-1d-reflected-blend-muscl",
    "f9-bc-2d-reflected-blend-muscl", "f9-bc-2d-subsonic-blend-muscl",
    "f9-blend-muscl-line", "f9-muscl-closure-graded-square-vanleer-copy-owner",
    *(f"f9-muscl-closure-{geometry}-{limiter}-blend"
      for geometry, limiters in (
          ("graded-square", ("barth-jespersen", "mc", "minmod", "none", "superbee", "vanalbada")),
          ("line", ("mc", "minmod", "none", "superbee", "vanalbada")),
      ) for limiter in limiters),
)
SHAPES = tuple(product((1, 2), ("ssprk2", "ssprk3"), ("epo", "check")))
POLYGONS = ("triangle", "trapezoid")


def shape_name(dimension, method, correction):
    return f"f9-compact-shape-{dimension}d-{method}-{correction}"


def names():
    return (*OVERLAP, *(shape_name(*row) for row in SHAPES),
            *(f"f9-compact-check-alias-{d}d" for d in (1, 2)),
            *(f"f9-polygon-legacy-{shape}" for shape in POLYGONS))


def compact_name(name):
    return f"{name}-compact"


def stage_cases(cases):
    for dimension, method, correction in SHAPES:
        template = "f9-periodic-line" if dimension == 1 else "f9-periodic-affine"
        case = json.loads((cases/f"{template}.json").read_bytes())
        case["time"]["integrator"] = method
        case["scheme"]["correction"] = correction
        if dimension == 2:
            del case["scheme"]["weno_epsilon"]
            case["scheme"].update(reconstruction="muscl", limiter="none")
        (cases/f"{shape_name(dimension, method, correction)}.json").write_bytes(canonical(case))
    for dimension in (1, 2):
        source = cases/f"f9-bc-{dimension}d-subsonic-check-weno-js5.json"
        case = json.loads(source.read_bytes())
        del case["scheme"]["correction"]
        case["scheme"]["invariant_domain"] = {"mode": "check"}
        (cases/f"f9-compact-check-alias-{dimension}d.json").write_bytes(canonical(case))
    for shape in POLYGONS:
        case = json.loads((cases/f"legacy-shape-{shape}.json").read_bytes())
        case["time"].update(dt=1/4096, cfl_max=1/8)
        case["evidence"] = {"kind": "f9-stage-v1"}
        (cases/f"f9-polygon-legacy-{shape}.json").write_bytes(canonical(case))
    for name in names():
        case = json.loads((cases/f"{name}.json").read_bytes())
        case["evidence"] = {"kind": KIND}
        (cases/f"{compact_name(name)}.json").write_bytes(canonical(case))


def digest(value):
    return hashlib.sha256(canonical(value)).hexdigest()


def projected_steps(run):
    previous = run["initial_words"]
    steps = []
    for step in run["steps"]:
        keys = {"step", "time_word", "dt_word", "next_time_word", "components", "stages"}
        if run["correction"] == "blend-reconstruction":
            keys.add("reconstruction_blend_total")
        assert set(step) == keys
        visits = []
        for row in step["stages"]:
            keys = ("label", "kind", "output_words")
            if row["kind"] == "forward":
                assert row["input_words"] == previous
                keys += ("time_word", "cell_rate_words", "mean_entropy_ledger")
            else:
                assert row["kind"] == "blend"
                if "epo_stage_checks" in row:
                    keys += ("epo_stage_checks",)
            visit = {key: row[key] for key in keys} | {"regenerated_stage_sha256": digest(row)}
            for kind, geometry in (("interior", "inside"), ("boundary", "outside")):
                if row["kind"] == "forward":
                    assert len(row[kind]) == len(run["mesh"][geometry])
                    for i, face in enumerate(row[kind]):
                        assert face["face"] == i
                    visit[kind] = [face["transfer_words"] for face in row[kind]]
            visits.append(visit)
            previous = row["output_words"]
        steps.append(step | {"stages": visits})
    assert previous == run["final_words"]
    return steps


def checked_batch_steps(command, native, case, binary, result, *, verified_executable=None):
    limit = 384*1024**2
    with result.open("rb") as stream:
        raw = stream.read(limit+1)
    assert len(raw) <= limit and raw.endswith(b"\n") and not raw.endswith(b"\n\n")
    body = native["run"]
    assert native["kind"] == KIND and native["schema_version"] == 1
    assert native["trace_sha256"] == digest(body) and body["mesh_sha256"] == digest(body["mesh"])
    executable = digest_path(binary) if verified_executable is None else verified_executable
    assert body["case_sha256"] == digest_path(case) and body["executable_sha256"] == executable
    assert command == {"batch":str(result),"batch_sha256":hashlib.sha256(raw[:-1]).hexdigest(),
                       "status":"verified","guarantee":False,"kind":KIND,
                       "level":"binary64-replay","schema_version":1}
    batch = json.loads(raw)
    assert raw == canonical(batch)+b"\n"
    entries = batch["steps"]
    assert batch == {"schema_version":1,"kind":"f9-stage-expanded-batch-v1",
                     "status":"verified","level":"binary64-replay","guarantee":False,
                     "trace_sha256":native["trace_sha256"],"mesh_sha256":body["mesh_sha256"],
                     "case_sha256":body["case_sha256"],"executable_sha256":body["executable_sha256"],
                     "step_count":len(body["steps"]),"steps":entries}
    assert len(entries)==len(body["steps"])<=256
    result = []
    for i,entry in enumerate(entries):
        step = entry["step"]
        assert entry == {"step_index":i,"step":step,"step_sha256":digest(step)}
        assert step["step"] == i and len(canonical(step))+1 <= 64*1024**2
        result.append(step)
    assert projected_steps(body | {"steps":result}) == body["steps"]
    return result


def check_expansion(command, case, ordinary_case, work, ordinary, compact):
    output = work/"expanded"
    archive = work/"compact"
    assert command(case, "--f9-verify", archive, "--f9-expand-step", "0", "--output", output)["status"] == "verified"
    step = ordinary["run"]["steps"][0]
    expanded = json.loads((output/"f9-expanded-step.json").read_bytes())
    assert expanded == {"schema_version": 1, "kind": "f9-stage-expanded-v1",
                        "level": "binary64-replay", "guarantee": False,
                        "trace_sha256": compact["trace_sha256"],
                        "case_sha256": compact["run"]["case_sha256"],
                        "executable_sha256": compact["run"]["executable_sha256"],
                        "step_index": 0, "step_sha256": digest(step), "step": step}
    bad = work/"invalid-expansion"
    for index in ("", "01", "1_0", "+1", "-1", "١"):
        refused = command(case, "--f9-verify", archive, "--f9-expand-step", index, "--output", bad, status=2)
        assert (refused["kind"], refused["reason"]) == ("f9-stage-v1", "invalid-f9-expand-index")
    refused = command(case, "--f9-verify", archive, "--f9-expand-step", "1", "--output", bad, status=2)
    assert (refused["kind"], refused["reason"]) == (KIND, "f9-expand-step-out-of-range")
    refused = command(ordinary_case, "--f9-verify", work/"ordinary", "--f9-expand-step", "0", "--output", bad, status=2)
    assert refused["reason"] == "f9-expand-requires-compact"
    assert command(case, "--f9-verify", work/"ordinary", status=2)["reason"] == "f9-report-schema"
    assert command(ordinary_case, "--f9-verify", archive, status=2)["reason"] == "f9-report-schema"

    native = archive/"f9-trace.json"
    unchanged = native.read_bytes()
    for edit in ("output", "clock", "digest", "order", "missing", "extra", "face", "mesh", "case", "binary"):
        observed = json.loads(unchanged)
        run = observed["run"]
        visits = run["steps"][0]["stages"]
        first = visits[0]
        reason = "f9-stage-ledger-mismatch"
        if edit == "output":
            first["output_words"][0][0] = str(int(first["output_words"][0][0]) ^ 1)
        elif edit == "clock":
            first["time_word"] = word(1/8)
        elif edit == "digest":
            first["regenerated_stage_sha256"] = "0"*64
        elif edit == "order":
            visits[0], visits[1] = visits[1], visits[0]
        elif edit == "missing":
            visits.pop()
        elif edit == "extra":
            visits.append(visits[-1])
        elif edit == "face":
            faces = first["interior"]
            distinct = next(i for i, transfer in enumerate(faces) if transfer != faces[0])
            faces[0], faces[distinct] = faces[distinct], faces[0]
        elif edit == "mesh":
            volumes = run["mesh"]["volumes"]
            volumes[0] = str(int(volumes[0]) ^ 1)
            run["mesh_sha256"] = digest(run["mesh"])
        elif edit == "case":
            run["case_sha256"] = "0"*64
            reason = "case-mismatch"
        elif edit == "binary":
            run["executable_sha256"] = "0"*64
            reason = "executable-mismatch"
        observed["trace_sha256"] = digest(run)
        try:
            native.write_bytes(canonical(observed))
            refused = command(case, "--f9-verify", archive, "--f9-expand-step", "0", "--output", bad, status=2)
            assert (refused["kind"], refused["reason"]) == (KIND, reason)
        finally:
            native.write_bytes(unchanged)
        assert not bad.exists()


def check_batch_export(command, binary, case, ordinary_case, work, ordinary, compact):
    batch_dir = work/"batch"
    result = batch_dir/"f9-expanded-batch.json"
    assert not result.exists()
    verdict = command(case,"--f9-verify",work/"compact","--f9-expand-all-steps","--output",batch_dir)
    assert checked_batch_steps(verdict,compact,case,binary,result) == ordinary["run"]["steps"]

    refused = command(ordinary_case,"--f9-verify",work/"ordinary","--f9-expand-all-steps",
                      "--output",work/"batch-refused",status=2)
    assert refused["reason"] == "f9-expand-requires-compact"
    assert not (work/"batch-refused").exists()

    unchanged = json.loads(result.read_bytes())
    for mutation in ("wrong-identity","missing-step","shifted-index","rehashed-visit","status"):
        change = json.loads(result.read_bytes())
        if mutation == "wrong-identity":
            change["mesh_sha256"] = "0"*64
        elif mutation == "missing-step":
            change["steps"].pop()
        elif mutation == "shifted-index":
            change["steps"][0]["step_index"] = 1
        elif mutation == "rehashed-visit":
            entry = change["steps"][0]
            entry["step"]["stages"][0]["time_word"] = "1"
            entry["step_sha256"] = digest(entry["step"])
        else:
            change["status"] = "refused"
        assert unchanged != change
        bad = batch_dir/f"bad-{mutation}.json"
        bad.write_bytes(canonical(change)+b"\n")
        receipt = verdict | {"batch":str(bad),"batch_sha256":digest(change)}
        try:
            checked_batch_steps(receipt,compact,case,binary,bad)
        except AssertionError:
            pass
        else:
            raise AssertionError(f"batch recipient accepted {mutation}")



def check_empty_batch(binary, fixtures, target, dimension):
    template = "f9-periodic-line" if dimension==1 else "f9-periodic-affine"
    config = json.loads((fixtures/f"{template}.json").read_bytes())
    config.pop("exact_solution",None)
    config["scheme"] = {"reconstruction":"first-order"}
    config["time"] = {"policy":"fixed","integrator":"fe","steps":0,"cfl":1/256,"cfl_max":1/8}
    config["evidence"] = {"kind":KIND}
    target.mkdir(parents=True)
    case = target/"case.json"
    case.write_bytes(canonical(config))
    run = target/"run"
    batch = target/"batch"
    deadline = monotonic()+600
    assert invoke(binary,target,case,"--output",run,deadline=deadline)["status"]=="complete"
    verdict = invoke(binary,target,case,"--f9-verify",run,"--f9-expand-all-steps","--output",batch,deadline=deadline)
    trace = json.loads((run/"f9-trace.json").read_bytes())
    steps = checked_batch_steps(verdict,trace,case,binary,batch/"f9-expanded-batch.json")
    assert steps == []
    (batch/"f9-expanded-batch-status.json").write_bytes(canonical(verdict))



def check_install(install, target):
    fixtures = install/"share/cfdlean/f9"
    binary_digests = {d: digest_path(install/"bin"/f"fv{d}d") for d in (1, 2)}
    for d in (1,2):
        check_empty_batch(install/"bin"/f"fv{d}d",fixtures,target/f"batch-empty-{d}d",d)
    for name in names():
        case_path = fixtures/f"{name}.json"
        compact_path = fixtures/f"{compact_name(name)}.json"
        config = json.loads(case_path.read_bytes())
        dimension = config["schema_version"]
        binary = install/"bin"/f"fv{dimension}d"
        work = target/name
        work.mkdir(parents=True)

        def command(case, *args, status=0):
            return invoke(binary, work, case, *args, status=status, deadline=deadline)

        deadline = monotonic()+600
        for case, folder, kind in ((case_path, "ordinary", "f9-stage-v1"), (compact_path, "compact", KIND)):
            output = work/folder
            captured = command(case, "--output", output)
            checked = command(case, "--f9-verify", output)
            assert (captured["kind"], captured["status"]) == (kind, "complete")
            assert (checked["kind"], checked["status"], checked["level"]) == (kind, "verified", "binary64-replay")
        ordinary = json.loads((work/"ordinary/f9-trace.json").read_bytes())
        compact = json.loads((work/"compact/f9-trace.json").read_bytes())
        run = ordinary["run"]
        assert ordinary["trace_sha256"] == digest(run)
        assert run["case_sha256"] == digest_path(case_path)
        assert run["executable_sha256"] == binary_digests[dimension]
        body = run | {"steps": projected_steps(run), "case_sha256": digest_path(compact_path)}
        assert compact == ordinary | {"kind": KIND, "run": body, "trace_sha256": digest(body)}
        if name in (shape_name(dimension, "ssprk3", "epo"), GRADED_BJ_EXPANSION):
            check_expansion(command, compact_path, case_path, work, ordinary, compact)
            check_batch_export(command,binary,compact_path,case_path,work,ordinary,compact)
        (work/"receipt.json").write_bytes(canonical({
            "case": name, "executed_selectors": executed_keys(config, ordinary, decoded),
            "legacy_check_spelling": "invariant_domain" in config["scheme"],
            "ordinary_trace_sha256": ordinary["trace_sha256"], "compact_trace_sha256": compact["trace_sha256"],
            "ordinary_case_sha256": run["case_sha256"], "compact_case_sha256": body["case_sha256"],
            "executable_sha256": binary_digests[dimension],
            "row_kinds": sorted({(row["kind"], "epo_stage_checks" in row)
                                 for step in body["steps"] for row in step["stages"]}),
        }))
