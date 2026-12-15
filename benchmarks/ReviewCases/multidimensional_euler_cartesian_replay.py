"""Exercise the ordinary Cartesian Euler routes and the MD64 refusal controls."""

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
        "schema_version": 2,
        "model": {"name": "euler", "gamma": 1.4},
        "mesh": {"kind": "periodic-2d", "cells": 8, "shear": 0},
        "initial_condition": {"sampling": {"kind": "gauss", "points": 5},
                              "density": "1 + sin(2*pi*(x+2*y))/16",
                              "velocity": ["1/2", "1/4"], "pressure": "1"},
        "scheme": scheme,
        "time": {"integrator": "ssprk3", "policy": "fixed", "cfl": 1/64, "cfl_max": 1/2,
                 "final_time": 1/256},
    }


def moments(rows, volume):
    return [volume * sum(value(cell[k]) for cell in rows) for k in range(4)]


def compare_trace(solver, trace, checked):
    with solver.open("rb") as binary:
        assert trace["executable_sha256"] == file_digest(binary, "sha256").hexdigest()
    assert trace["components"] == ["density", "x_momentum_density", "y_momentum_density", "total_energy_density"]
    assert trace["count"] == len(checked["prefixes"]) >= 2
    assert trace["final_time_word"] == trace["target_word"] == word(1 / 256)
    assert trace["steps"][-1]["final"] and trace["steps"][-1]["output"] == trace["final"]
    width = Fraction(1, trace["n"])
    volume = width * width
    assert value(trace["spacing_word"]) == width
    assert value(trace["shear_word"]) == 0
    assert value(trace["gamma_word"]) == Fraction(1.4)
    assert all(value(w) == volume for w in trace["volume_words"])
    assert Fraction(checked["exact_dt_sum"]) == sum(value(r["dt_word"]) for r in trace["steps"])
    held = trace["initial"]
    for row in trace["steps"]:
        assert row["input"] == row["slots"][0] == held
        assert row["output"] == row["slots"][5]
        assert [(v["visit"], v["input_slot"], v["output_slot"]) for v in row["fe_visits"]] == [
            (1, 0, 1), (2, 1, 2), (3, 3, 4)]
        assert all(value(v["native_cfl_word"]) <= Fraction(1, 2) for v in row["fe_visits"])
        held = row["output"]
    return [str(b - a) for a, b in zip(moments(trace["initial"], volume), moments(held, volume), strict=True)]


def run_case(solver, replay, output, label, spec, expected=None):
    directory = output / label
    directory.mkdir()
    case, trace, certificate = (directory / name for name in ("case.json", "native.json", "checked.json"))
    write_json(case, spec)
    native, native_seconds = invoke([solver, "--case", case, "--md64-trace", trace])
    assert native.returncode == 0, native.stdout + native.stderr
    negatives = altered_traces(directory, trace) if label == "weno-js5" else []
    proof, replay_seconds = invoke([replay, solver, case, trace, *(p for p, _ in negatives)])
    certificate.write_text(proof.stdout)
    checked = json.loads(proof.stdout)
    if expected:
        assert proof.returncode == 1 and checked == {"status": "refused", "reason": expected}, checked
        assert "prefixes" not in checked
        return {"case": label, "native_admission": True, **checked}
    assert proof.returncode == 0, proof.stdout + proof.stderr
    record = json.loads(trace.read_text())
    assert checked["trace_sha256"] == sha256(trace.read_bytes()).hexdigest()
    assert checked["status"] == "certified"
    assert checked["precision"] in ((1024, 1536) if label == "weno-js5" else (160, 320))
    if label == "weno-js5":
        assert record["prepared"]
        assert len(record["weno_numeral_words"]) == 81
        assert len(record["quadrature_words"]) == 3
    for (path, reason), outcome in zip(negatives, checked["negative_controls"], strict=True):
        assert outcome == {"trace": str(path), "status": "refused", "reason": reason}
    defect = compare_trace(solver, record, checked)
    return {
        "case": label, "steps": record["count"], "precision": checked["precision"],
        "native_admission": True, "status": checked["status"], "native_seconds": native_seconds,
        "replay_seconds": replay_seconds, "dyadic_checker_milliseconds": checked["dyadic_checker_milliseconds"],
        "exact_dt_sum": checked["exact_dt_sum"], "signed_component_conservation_defect": defect,
        "negative_controls": checked["negative_controls"],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", type=lambda p: Path(p).resolve())
    parser.add_argument("replay", type=lambda p: Path(p).resolve())
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    records = [run_case(args.solver, args.replay, args.output, method, fixture(method))
               for method in ("first-order", "muscl", "weno-js5")]
    write_json(args.output / "report.json", records)
    fixed = [
        ("uniform", "1", "1", None),
        ("jump", "if x < 1/2 then 1 else 1/2", "if x < 1/2 then 1 else 1/2", None),
        ("positive-margin", "1/1048576", "1/1048576", None),
        ("density-margin", "1/33554432", "1/1048576", "density-margin"),
        ("pressure-margin", "1/1048576", "1/33554432", "pressure-margin"),
    ]
    controls = []
    for label, density, pressure, expected in fixed:
        spec = fixture("first-order")
        spec["initial_condition"].update(density=density, pressure=pressure, velocity=["0", "0"])
        controls.append(run_case(args.solver, args.replay, args.output, label, spec, expected))
    typed, _ = invoke([args.replay, "--controls"])
    assert typed.returncode == 0, typed.stdout + typed.stderr
    write_json(args.output / "controls.json", {"native": controls, "typed": json.loads(typed.stdout)})


if __name__ == "__main__":
    main()
