"""Exercise the ordinary first-order, van Leer and WENO fv1d Euler traces."""

import argparse
from fractions import Fraction
from hashlib import file_digest, sha256
import json
from pathlib import Path

from multidimensional_burgers_replay import altered_traces, invoke, value, word, write_json


def fixture(method):
    scheme = {"first-order": {"reconstruction": "first-order"},
              "muscl": {"reconstruction": "muscl", "limiter": "vanleer"},
              "weno-js5": {"reconstruction": "weno-js5", "weno_epsilon": 2**-20}}[method]
    return {
        "schema_version": 1,
        "model": {"name": "euler", "gamma": 1.4},
        "mesh": {"cells": 8, "grading": {"kind": "uniform"}},
        "initial_condition": {"sampling": {"kind": "gauss", "points": 5},
                              "density": "1 + sin(2*pi*x)/16", "velocity": "1/2", "pressure": "1"},
        "scheme": scheme,
        "time": {"integrator": "ssprk3", "policy": "fixed", "cfl": 1/64, "cfl_max": 1/2,
                 "final_time": 1/256},
    }


def moments(rows, width):
    return [width * sum(value(cell[k]) for cell in rows) for k in range(3)]


def compare_trace(solver, trace, checked):
    with solver.open("rb") as binary:
        assert trace["executable_sha256"] == file_digest(binary, "sha256").hexdigest()
    assert trace["components"] == ["density", "x_momentum_density", "total_energy_density"]
    assert trace["count"] == len(checked["prefixes"]) >= 2
    assert trace["final_time_word"] == trace["target_word"] == word(1 / 256)
    assert trace["steps"][-1]["final"] and trace["steps"][-1]["output"] == trace["final"]
    width = Fraction(1, trace["n"])
    assert all(value(w) == width for w in trace["width_words"])
    assert value(trace["gamma_word"]) == Fraction(1.4)
    assert Fraction(checked["exact_dt_sum"]) == sum(value(r["dt_word"]) for r in trace["steps"])
    held = trace["initial"]
    for row in trace["steps"]:
        assert row["input"] == row["slots"][0] == held
        assert row["output"] == row["slots"][5]
        assert [(v["visit"], v["input_slot"], v["output_slot"]) for v in row["fe_visits"]] == [
            (1, 0, 1), (2, 1, 2), (3, 3, 4)]
        assert all(value(v["native_cfl_word"]) <= Fraction(1, 2) for v in row["fe_visits"])
        held = row["output"]
    return [str(b - a) for a, b in zip(moments(trace["initial"], width), moments(held, width), strict=True)]


def run_case(solver, replay, output, method):
    directory = output / method
    directory.mkdir()
    case, trace, certificate = (directory / name for name in ("case.json", "native.json", "checked.json"))
    write_json(case, fixture(method))
    native, native_seconds = invoke([solver, "--case", case, "--md64-trace", trace])
    assert native.returncode == 0, native.stdout + native.stderr
    negatives = altered_traces(directory, trace) if method == "weno-js5" else []
    proof, replay_seconds = invoke([replay, solver, case, trace, *(p for p, _ in negatives)])
    assert proof.returncode == 0, proof.stdout + proof.stderr
    certificate.write_text(proof.stdout)
    record, checked = json.loads(trace.read_text()), json.loads(proof.stdout)
    assert checked["trace_sha256"] == sha256(trace.read_bytes()).hexdigest()
    assert checked["status"] == "certified"
    assert checked["precision"] in ((1024, 1536) if method == "weno-js5" else (160, 320))
    for (path, reason), outcome in zip(negatives, checked["negative_controls"], strict=True):
        assert outcome == {"trace": str(path), "status": "refused", "reason": reason}
    defect = compare_trace(solver, record, checked)
    return {
        "method": method, "steps": record["count"], "precision": checked["precision"],
        "native_seconds": native_seconds, "replay_seconds": replay_seconds,
        "dyadic_checker_milliseconds": checked["dyadic_checker_milliseconds"],
        "exact_dt_sum": checked["exact_dt_sum"],
        "signed_component_conservation_defect": defect,
        "negative_controls": checked["negative_controls"],
    }



def run_control(solver, replay, output, label, density, pressure, expected=None):
    directory = output / label
    directory.mkdir()
    case, trace, proof = (directory / name for name in ("case.json", "native.json", "checked.json"))
    spec = fixture("first-order")
    spec["initial_condition"].update(density=density, pressure=pressure, velocity="0")
    write_json(case, spec)
    native, _ = invoke([solver, "--case", case, "--md64-trace", trace])
    assert native.returncode == 0, native.stdout + native.stderr
    result, _ = invoke([replay, solver, case, trace])
    checked = json.loads(result.stdout)
    proof.write_text(result.stdout)
    if expected:
        assert result.returncode == 1 and checked == {"status": "refused", "reason": expected}, checked
        assert "prefixes" not in checked
        return {"control": label, "native_admission": True, **checked}
    assert result.returncode == 0 and checked["status"] == "certified", result.stdout + result.stderr
    native_trace = json.loads(trace.read_text())
    defect = compare_trace(solver, native_trace, checked)
    return {"control": label, "native_admission": True, "status": checked["status"],
            "steps": native_trace["count"], "signed_component_conservation_defect": defect}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", type=lambda p: Path(p).resolve())
    parser.add_argument("replay", type=lambda p: Path(p).resolve())
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    records = [run_case(args.solver, args.replay, args.output, method)
               for method in ("first-order", "muscl", "weno-js5")]
    write_json(args.output / "report.json", records)
    controls = [
        ("uniform", "1", "1", None),
        ("jump", "if x < 1/2 then 1 else 1/2", "if x < 1/2 then 1 else 1/2", None),
        ("positive-margin", "1/1048576", "1/1048576", None),
        ("density-margin", "1/33554432", "1/1048576", "density-margin"),
        ("pressure-margin", "1/1048576", "1/33554432", "pressure-margin"),
    ]
    write_json(args.output / "controls.json",
               [run_control(args.solver, args.replay, args.output, *control) for control in controls])


if __name__ == "__main__":
    main()
