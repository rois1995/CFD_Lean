"""Exercise the three ordinary Cartesian Burgers routes and reject misbound traces."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import time

from multidimensional_entropy_oracle import first_order, periodic_faces


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def value(word):
    return Fraction(struct.unpack(">d", int(word).to_bytes(8, "big"))[0])


def fixture(method, uniform):
    scheme = {"first-order": {"reconstruction": "first-order"},
              "muscl": {"reconstruction": "muscl", "limiter": "vanleer"},
              "weno-js5": {"reconstruction": "weno-js5", "weno_epsilon": 2**-20}}[method]
    return {
        "schema_version": 2,
        "model": {"name": "burgers"},
        "mesh": {"kind": "periodic-2d", "cells": 8, "shear": 0},
        "initial_condition": {"sampling": {"kind": "gauss", "points": 5},
                              "u": "3/4" if uniform else "3/4 + sin(2*pi*(x+2*y))/16"},
        "scheme": scheme,
        "time": {"integrator": "ssprk3", "policy": "fixed", "cfl": 1/64, "cfl_max": 1/2, "final_time": 1/256},
    }


def invoke(command):
    start = time.monotonic()
    run = subprocess.run(command, capture_output=True, text=True, timeout=600, check=False)
    return run, time.monotonic() - start


def run_case(solver, replay, output, method, uniform=False):
    name = "uniform" if uniform else method
    directory = output / name
    directory.mkdir()
    case, trace, proof = (directory / name for name in ("case.json", "native.json", "checked.json"))
    write_json(case, fixture(method, uniform))
    result, native_time = invoke([solver, "--case", case, "--md64-trace", trace])
    assert result.returncode == 0, result.stderr
    result, replay_time = invoke([replay, solver, case, trace])
    assert result.returncode == 0, result.stdout + result.stderr
    certificate, native = json.loads(result.stdout), json.loads(trace.read_text())
    assert certificate["status"] == "certified"
    assert certificate["trace_sha256"] == sha256(trace.read_bytes()).hexdigest()
    assert native["count"] == len(certificate["prefixes"]) >= 2
    assert native["final_time_word"] == native["target_word"]
    assert native["steps"][-1]["final"] and native["steps"][-1]["output"] == native["final"]
    initial = [value(cell[0]) for cell in native["initial"]]
    final = [value(cell[0]) for cell in native["final"]]
    assert (initial == final) == uniform
    if method != "first-order":
        row = native["steps"][0]
        q = Fraction(1, 8)
        fo, _, _ = first_order(initial, periodic_faces(8, 8, q, q), q*q, value(row["dt_word"]))
        high = [value(cell[0]) for cell in row["slots"][1]]
        certified_error = Fraction(certificate["prefixes"][0]["slots"][1]["maximum_component_error"])
        assert max(abs(a - b) for a, b in zip(fo, high)) > certified_error
    write_json(proof, certificate)
    reports = [slot for prefix in certificate["prefixes"] for slot in prefix["slots"]]
    return {"case": name, "steps": native["count"], "precision": certificate["precision"],
            "native_seconds": native_time, "replay_seconds": replay_time,
            "maximum_width": str(max(Fraction(slot["maximum_width"]) for slot in reports)),
            "exact_dt_sum": certificate["exact_dt_sum"]}


def refused_cases(solver, replay, output):
    directory = output / "weno-js5"
    case, original = directory / "case.json", directory / "native.json"
    failures = []
    for name in ("altered-stage", "truncated", "rebound"):
        candidate = json.loads(original.read_text())
        if name == "altered-stage":
            word = int(candidate["steps"][1]["slots"][4][0][0])
            candidate["steps"][1]["slots"][4][0][0] = str(word ^ 1)
            expected = "stage-word-mismatch prefix 2 slot 4"
        elif name == "truncated":
            candidate["steps"].pop()
            expected = "incomplete-run"
        else:
            candidate["executable_sha256"] = "0"*64
            expected = "unqualified-executable"
        altered = directory / f"{name}.json"
        write_json(altered, candidate)
        check, _ = invoke([replay, solver, case, altered])
        result = json.loads(check.stdout)
        assert check.returncode == 1 and result["status"] == "refused" and expected in result["reason"]
        failures.append({"control": name, "expected": expected})
    return failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", type=Path)
    parser.add_argument("replay", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    solver, replay, output = (getattr(args, name).resolve() for name in ("solver", "replay", "output"))
    output.mkdir(parents=True, exist_ok=True)
    successes = [run_case(solver, replay, output, method) for method in ("first-order", "muscl", "weno-js5")]
    successes.append(run_case(solver, replay, output, "first-order", uniform=True))
    write_json(output / "report.json", {"accepted": successes, "refused": refused_cases(solver, replay, output)})


if __name__ == "__main__":
    main()
