"""Check actual F9 stage clocks and time-dependent exterior samples."""

import copy
import hashlib
import json
import math
from functools import partial
from itertools import product
from time import monotonic

from check_f8_installed import word
from check_f9_installed import canonical, close, decoded, digest_path, invoke
from f9_executed_keys import executed_keys
from f9_smooth_contact import make_case


SCHEDULES = {
    "fixed-dt": {"policy":"fixed","dt":1/4096,"steps":1},
    "cfl-fixed-steps": {"policy":"fixed","cfl":1/256,"steps":1},
    "cfl-fixed-final": {"policy":"fixed","cfl":1/256,"final_time":1/4096},
    "cfl-adaptive-final": {"policy":"adaptive","cfl":1/256,"final_time":1/4096},
}
LABELS = {"fe":(0,), "ssprk2":(0,1), "ssprk3":(0,1,3)}
ROWS = tuple(product((1,2),("muscl","weno-js5"),LABELS,SCHEDULES))


def name_for(dimension, method, integrator, schedule):
    return f"f9-clock-{dimension}d-{method}-{integrator}-{schedule}"


def stage_cases(cases):
    for dimension,method,integrator,schedule in ROWS:
        case = make_case(dimension,8,method,"check",1/4096)
        case["time"] = SCHEDULES[schedule] | {"integrator":integrator,"cfl_max":1/8}
        name = name_for(dimension,method,integrator,schedule)
        (cases/f"{name}.json").write_bytes(canonical(case))


def check_clocks(config, run, *, check_exterior=True):
    time = config["time"]
    current = 0.0
    boundary_count = 0
    boundary = config.get("boundary_condition", {}).get("kind", "periodic")
    for step in run["steps"]:
        dt = decoded(step["dt_word"])
        assert dt > 0 and decoded(step["time_word"]) == current
        expected = {0:current,1:current+dt,3:current+dt/2}
        visit_labels = []
        for stage in step["stages"]:
            if stage["kind"] != "forward":
                continue
            label = stage["label"]
            visit_labels.append(label)
            t = decoded(stage["time_word"])
            assert t == expected[label]
            for face in stage["boundary"]:
                for node in face["nodes"]:
                    actual = node["realized"]
                    if boundary == "copy-owner":
                        assert actual["branch"] == "copy-owner" and not actual["samples"]
                    elif check_exterior:
                        assert actual["branch"] == "far-field"
                        samples = {f["field"]: decoded(f["word"]) for f in actual["samples"]}
                        x,y = map(decoded,node["point_words"])
                        phase = x-t/4 if run["dimension"] == 1 else x+y-t/2
                        close(samples["rho"],1+math.sin(2*math.pi*phase)/8,"Euler exterior at executed stage time")
                    boundary_count += 1
        assert tuple(visit_labels) == LABELS[time["integrator"]]
        current += dt
        assert decoded(step["next_time_word"]) == current
        if "dt" in time:
            assert dt == time["dt"]
    assert bool(boundary_count) == ("boundary_condition" in config)
    assert decoded(run["t_final_word"]) == current
    if "steps" in time:
        assert len(run["steps"]) == time["steps"]
    else:
        assert current == time["final_time"]


def check_install(install, target):
    for row in ROWS:
        dimension,method,integrator,schedule = row
        name = name_for(*row)
        work = target/name
        work.mkdir(parents=True)
        binary = install/"bin"/f"fv{dimension}d"
        case = install/"share/cfdlean/f9"/f"{name}.json"
        command = partial(invoke,binary,work,deadline=monotonic()+600)
        output = work/"run"
        config = json.loads(case.read_bytes())
        assert command(case,"--output",output)["status"] == "complete"
        assert command(case,"--f9-verify",output)["status"] == "verified"
        native = output/"f9-trace.json"
        original = native.read_bytes()
        trace = json.loads(original)
        check_clocks(config,trace["run"])
        checked = ["stage-clock"]
        if method=="weno-js5" and integrator=="ssprk3" and schedule=="cfl-adaptive-final":
            checked.append("changed-trace-word")
            altered = copy.deepcopy(trace)
            stage = altered["run"]["steps"][0]["stages"][0]
            stage["time_word"] = word(1/8)
            altered["trace_sha256"] = hashlib.sha256(canonical(altered["run"])).hexdigest()
            try:
                native.write_bytes(canonical(altered))
                assert command(case,"--f9-verify",output,status=2)["reason"] == "f9-stage-ledger-mismatch"
            finally:
                native.write_bytes(original)
        receipt={"case":name,"case_sha256":digest_path(case),"executable_sha256":digest_path(binary),
                 "trace_sha256":trace["trace_sha256"],"executed_selectors":executed_keys(config,trace,decoded),
                 "checked_controls":checked}
        (work/"receipt.json").write_bytes(canonical(receipt))
