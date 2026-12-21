"""Exercise the three periodic-line first-order geometry selectors on the installed driver."""

import hashlib
import json
from fractions import Fraction
from functools import partial
from itertools import product
from time import monotonic

from check_f8_installed import word
from check_f9_installed import canonical, decoded, digest_path, invoke
from check_f9_schedule_routes import LABELS, SCHEDULES, check_clocks
from check_f9_speed_routes import POLICIES, check_stage
from f9_executed_keys import executed_keys


GRADINGS = {
    "periodic-line": {"kind": "uniform"},
    "periodic-line-equal-widths": {"kind": "widths", "values": [1/8] * 8},
    "periodic-line-graded": {"kind": "widths", "values": [w/16 for w in (1, 2, 2, 3, 1, 2, 2, 3)]},
}
ROWS = sorted(product(GRADINGS, POLICIES, LABELS, SCHEDULES))


def name_for(geometry, speed, integrator, schedule):
    return f"f9-first-order-{geometry}-{speed}-{integrator}-{schedule}"


def stage_cases(cases):
    template = (cases/"f9-periodic-line.json").read_bytes()
    for geometry, speed, integrator, schedule in ROWS:
        case = json.loads(template)
        case.pop("exact_solution")
        case["mesh"]["grading"] = GRADINGS[geometry]
        case["initial_condition"]["pressure"] = "1+cos(2*pi*x)/64"
        case["scheme"] = {"reconstruction": "first-order"}
        if speed != "legacy":
            case["scheme"]["rusanov_speed"] = speed
        case["time"] = SCHEDULES[schedule] | {"integrator": integrator, "cfl_max": 1/8}
        (cases/f"{name_for(geometry, speed, integrator, schedule)}.json").write_bytes(canonical(case))


def check_install(install, target):
    binary = install/"bin/fv1d"
    executable_sha = digest_path(binary)
    for geometry, speed, integrator, schedule in ROWS:
        name = name_for(geometry, speed, integrator, schedule)
        case_path = install/"share/cfdlean/f9"/f"{name}.json"
        case = json.loads(case_path.read_bytes())
        work = target/name
        work.mkdir(parents=True)
        run = partial(invoke, binary, work, case_path, deadline=monotonic()+600)
        output = work/"run"
        assert run("--output", output)["status"] == "complete"
        assert run("--f9-verify", output)["status"] == "verified"
        native = output/"f9-trace.json"
        original = native.read_bytes()
        trace = json.loads(original)
        body = trace["run"]
        expected = f"euler.{geometry}.segment.periodic.rusanov.first-order.na.legacy.{speed}.{integrator}.{schedule}.f9-stage-v1"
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
        receipt = {"case": name, "case_sha256": digest_path(case_path), "executable_sha256": executable_sha,
                   "trace_sha256": original_sha, "executed_selectors": keys,
                   "checked_controls": ["realized-transfer", "stage-clock", "changed-trace-word"]}
        (work/"receipt.json").write_bytes(canonical(receipt))
