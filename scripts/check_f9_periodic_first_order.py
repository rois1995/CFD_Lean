"""Exercise the periodic and indexed copy-owner first-order geometry selectors."""

import hashlib
import json
from fractions import Fraction
from functools import partial
from itertools import product
from time import monotonic

from check_f8_installed import fields, indexed_mesh, word
from check_f9_installed import canonical, decoded, digest_path, invoke
from check_f9_schedule_routes import LABELS, SCHEDULES, check_clocks
from check_f9_speed_routes import POLICIES, check_stage
from f9_executed_keys import executed_keys


GRADINGS = {
    "periodic-line": {"kind": "uniform"},
    "periodic-line-equal-widths": {"kind": "widths", "values": [1/8] * 8},
    "periodic-line-graded": {"kind": "widths", "values": [w/16 for w in (1, 2, 2, 3, 1, 2, 2, 3)]},
}
PLANAR = {"periodic-cartesian": (0, "rectangle", "x+y"),
          "periodic-sheared": (1/4, "sheared-quad", "x+3*y/4")}
INDEXED = {"indexed-copy-owner-rectangular": (0, "rectangle"),
           "indexed-copy-owner-sheared": (1/4, "sheared-quad")}
ROWS = sorted(product(GRADINGS.keys() | PLANAR.keys() | INDEXED.keys(), POLICIES, LABELS, SCHEDULES))


def name_for(geometry, speed, integrator, schedule):
    return f"f9-first-order-{geometry}-{speed}-{integrator}-{schedule}"


def stage_cases(cases):
    line = (cases/"f9-periodic-line.json").read_bytes()
    plane = (cases/"f9-periodic-affine.json").read_bytes()
    indexed = (cases/"f9-indexed-copy-owner.json").read_bytes()
    templates = dict.fromkeys(GRADINGS, line) | dict.fromkeys(PLANAR, plane) | dict.fromkeys(INDEXED, indexed)
    for geometry, speed, integrator, schedule in ROWS:
        case = json.loads(templates[geometry])
        case.pop("exact_solution", None)
        if geometry in GRADINGS:
            case["mesh"]["grading"] = GRADINGS[geometry]
            case["initial_condition"]["pressure"] = "1+cos(2*pi*x)/64"
        elif geometry in PLANAR:
            shear, _, phase = PLANAR[geometry]
            case["mesh"]["shear"] = shear
            case["initial_condition"]["density"] = f"1+sin(2*pi*({phase}))/16"
            case["initial_condition"]["pressure"] = f"1+cos(2*pi*({phase}))/64"
        else:
            shear, _ = INDEXED[geometry]
            case["description"] = f"First-order Euler on the indexed {geometry.rsplit('-', 1)[-1]} copy-owner mesh."
            case["mesh"] = indexed_mesh((8, 8), (("0", "1"), ("0", "1")), shear=shear)
            for face in case["mesh"]["boundaries"]:
                del face["center"]
            case["initial_condition"]["fields"] = fields(
                "1+sin(2*pi*(x+y))/32", "1+cos(2*pi*(x+y))/64", [1/8, 1/16])
        case["scheme"] = {"reconstruction": "first-order"}
        if speed != "legacy":
            case["scheme"]["rusanov_speed"] = speed
        case["time"] = SCHEDULES[schedule] | {"integrator": integrator, "cfl_max": 1/8}
        (cases/f"{name_for(geometry, speed, integrator, schedule)}.json").write_bytes(canonical(case))


def check_install(install, target):
    binaries = {d: install/"bin"/f"fv{d}d" for d in (1, 2)}
    executable_sha = {d: digest_path(path) for d, path in binaries.items()}
    for geometry, speed, integrator, schedule in ROWS:
        name = name_for(geometry, speed, integrator, schedule)
        case_path = install/"share/cfdlean/f9"/f"{name}.json"
        case = json.loads(case_path.read_bytes())
        dimension = case["schema_version"]
        shape = "segment" if geometry in GRADINGS else (PLANAR | INDEXED)[geometry][1]
        branch = "copy-owner" if geometry in INDEXED else "periodic"
        work = target/name
        work.mkdir(parents=True)
        run = partial(invoke, binaries[dimension], work, case_path, deadline=monotonic()+600)
        output = work/"run"
        capture = run("--output", output)
        replay = run("--f9-verify", output)
        assert capture["status"] == "complete" and replay["status"] == "verified"
        native = output/"f9-trace.json"
        original = native.read_bytes()
        trace = json.loads(original)
        body = trace["run"]
        expected = f"euler.{geometry}.{shape}.{branch}.rusanov.first-order.na.legacy.{speed}.{integrator}.{schedule}.f9-stage-v1"
        keys = executed_keys(case, trace, decoded)
        assert keys == [expected]
        check_clocks(case, body)
        for step in body["steps"]:
            for stage in step["stages"]:
                if stage["kind"] == "forward":
                    check_stage(stage, body["mesh"], Fraction(case["model"]["gamma"]),
                                speed, case["time"]["cfl_max"], decoded(step["dt_word"]))
        body["steps"][0]["stages"][0]["time_word"] = word(1/8)
        original_sha = trace["trace_sha256"]
        trace["trace_sha256"] = hashlib.sha256(canonical(body)).hexdigest()
        try:
            native.write_bytes(canonical(trace))
            assert run("--f9-verify", output, status=2)["reason"] == "f9-stage-ledger-mismatch"
        finally:
            native.write_bytes(original)
        receipt = {"case": name, "case_sha256": digest_path(case_path), "executable_sha256": executable_sha[dimension],
                   "trace_sha256": original_sha, "executed_selectors": keys,
                   "checked_controls": ["realized-transfer", "stage-clock", "changed-trace-word"],
                   "capture": capture | {"exit": 0}, "replay": replay | {"exit": 0}}
        (work/"receipt.json").write_bytes(canonical(receipt))
