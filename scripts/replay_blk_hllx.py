"""Replay frozen BLK-HLLX native controls, convergence, and existing case outputs."""

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from replay_u1_native import ROOT, git, replay_pair, write_case

sys.path.insert(0, str(ROOT / "tools"))
from convergence import burgers_mean
from run_data import Run


BASELINE = "774ef3b1cc2ccba6171370c7396e0ce65a9ae5d0"
CLAIMS = ["BLK-HLLX-REFINE", "BLK-HLLX-PATH", "BLK-EXT"]
HLL_CASES = {
    "fv1d": "hll-burgers-line.json",
    "periodic": "hll-burgers-periodic-grid.json",
    "indexed": "hll-burgers-indexed-triangles.json",
}


def run_case(binary, case, work, name, args=(), *, status=0, diagnostic=None):
    output = work / name
    cmd = [binary, "--case", case, "--output", output, *args]
    run = subprocess.run(cmd, cwd=ROOT, timeout=600, capture_output=True, text=True)
    if run.returncode != status or (diagnostic and diagnostic not in run.stderr):
        raise ValueError(f"{name}: expected exit {status} and {diagnostic!r}, got {run.returncode}: {run.stderr}")
    return Run(output) if status == 0 else None


def expect_manifest(run, flux, reason, claims):
    assert run.manifest["flux"] == flux
    assert run.manifest["exact_real_refinement"] == claims
    actual = run.manifest["certification"]
    assert (actual["status"], actual["reason"]) == ("unavailable", reason)


def native_controls(binaries, work):
    one, two = (binaries / x for x in ("fv1d", "fv2d"))
    one_case, periodic, indexed = (ROOT / "cases" / f for f in HLL_CASES.values())
    for name, binary, case in (("fv1d", one, one_case), ("periodic", two, periodic), ("indexed", two, indexed)):
        override = ("--cells", "8") if name == "periodic" else ()
        run = run_case(binary, case, work, name, override)
        expect_manifest(run, "hll", "requires-rusanov-flux", CLAIMS)
        print(json.dumps({"control": name, "manifest": "verified", "stages": run.manifest["run_summary"]}), flush=True)

    fixed = json.loads(indexed.read_text())
    path = work / "default-indexed.json"
    fixed["scheme"].pop("flux")
    write_case(path, fixed)
    run = run_case(two, path, work, "default-indexed")
    expect_manifest(run, "rusanov", "unsupported-indexed-burgers", ["BLK-HLLX-DRIVER", "BLK-INST", "BLK-PATH"])
    fixed["time"]["dt"] = 1
    write_case(path, fixed)
    run_case(two, path, work, "fixed-cfl-stop", status=2, diagnostic="step 1 stage 1 cell 1: CFL stop")
    fixed["scheme"]["flux"] = "hll"
    write_case(path, fixed)
    run_case(two, path, work, "hll-fixed-cfl-stop", status=2, diagnostic="step 1 stage 1 cell 1: CFL stop")
    fixed["scheme"].pop("flux")

    fixed["time"] = {"integrator": "fe", "policy": "adaptive", "cfl": 0.4, "final_time": 0.1}
    write_case(path, fixed)
    rusanov = run_case(two, path, work, "adaptive-rusanov")
    expect_manifest(rusanov, "rusanov", "unsupported-indexed-burgers", ["BLK-HLLX-DRIVER", "BLK-INST", "BLK-PATH"])
    fixed["scheme"]["flux"] = "hll"
    write_case(path, fixed)
    hll = run_case(two, path, work, "adaptive-indexed-hll")
    expect_manifest(hll, "hll", "requires-rusanov-flux", CLAIMS)
    assert hll.at_time().state != rusanov.at_time().state
    assert hll.history[-1]["boundary_rate_u"] != ""
    assert hll.manifest["final_time"] == 0.1
    print(json.dumps({"control": "indexed-fixed-and-adaptive", "manifest": "verified",
                      "distinct_transfer": True, "fixed_stage_stop": [1, 1, 1]}), flush=True)

    stop = json.loads(one_case.read_text())
    stop["mesh"] = {"cells": 4, "grading": {"kind": "widths", "values": [0.125, 0.375, 0.25, 0.25]}}
    stop["initial_condition"] = {"sampling": {"kind": "center"}, "u": "if x > 0.75 then 0.5 else 0.25"}
    stop["time"] = {"integrator": "ssprk2", "cfl": 1, "cfl_max": 1, "steps": 1}
    path = work / "later-stage.json"
    write_case(path, stop)
    run_case(one, path, work, "later-stage", status=2, diagnostic="step 1 stage 2 cell 0: CFL stop")
    assert not (work / "later-stage" / "run.json").exists()
    print(json.dumps({"control": "later-stage", "stop": [1, 2, 0]}), flush=True)

    zero = json.loads(one_case.read_text())
    zero["initial_condition"]["u"] = "0"
    path = work / "zero-rate.json"
    write_case(path, zero)
    run = run_case(one, path, work, "zero-rate")
    assert run.manifest["steps"] == 1 and run.manifest["final_time"] == 0.1
    assert run.manifest["run_summary"]["max_stage_cfl"] == 0
    zero["initial_condition"]["u"] = "1e154"
    write_case(path, zero)
    run_case(one, path, work, "invalid-transfer", status=2,
             diagnostic="step 0 stage initial cell 0: invalid Burgers HLL face signal, transfer or cell rate")
    print(json.dumps({"control": "zero-and-nonfinite", "verified": True}), flush=True)

    invalid = work / "invalid.json"
    for filename in ("advection-sine.json", "euler-density-wave.json", "advection2d-sine-cosine.json",
                     "euler2d-density-wave.json", "fixed-scalar-triangles.json", "fixed-euler-triangles.json"):
        case = json.loads((ROOT / "cases" / filename).read_text())
        for flux in ("rusanov", "hll"):
            case["scheme"]["flux"] = flux
            write_case(invalid, case)
            run_case(one if case["schema_version"] == 1 else two, invalid, work, invalid.stem, status=1,
                     diagnostic="$.scheme.flux: flux selection is only available for Burgers")
    incompatible = json.loads(one_case.read_text())
    incompatible["scheme"]["reconstruction"] = "muscl"
    write_case(invalid, incompatible)
    run_case(one, invalid, work, invalid.stem, status=1, diagnostic="$.scheme.flux: hll requires first-order")
    incompatible["scheme"]["reconstruction"] = "first-order"
    incompatible["time"]["cfl_max"] = 1.01
    write_case(invalid, incompatible)
    run_case(one, invalid, work, invalid.stem, status=1, diagnostic="$.time.cfl_max:")
    print(json.dumps({"control": "schema-rejections", "verified": True}), flush=True)

    request = work / "guarantees.json"
    method = {"precision": 40, "width_budget": "1", "error_budget": "1"}
    write_case(request, {"schema_version": 1, "methods": {"burgers-dyadic": method, "a-priori": {}}})
    flags = ["--guarantees", request, "--e1-budget", "1/1", "--e1s-budget", "1/1",
             "--e1i-budget", "1/1", "--e1i-width", "1/1", "--e1e-budget", "1/1", "--e1e-width", "1/1"]
    run = run_case(one, one_case, work, "certificates", flags)
    expect_manifest(run, "hll", "requires-rusanov-flux", CLAIMS)
    for name in ("trajectory_certification", "interval_trajectory_certification",
                 "euler_interval_trajectory_certification", "guarantees"):
        outcome = run.manifest[name]
        assert (outcome["status"], outcome["reason"]) == ("unavailable", "requires-rusanov-flux")
    assert run.manifest["guarantees"]["replay"] is None
    results = run.manifest["guarantees"]["results"]
    assert results.keys() == {"burgers-dyadic", "a-priori"} and all(
        result["status"] == "unavailable" for result in results.values())
    print(json.dumps({"control": "certificate-requests", "checked": list(results)}), flush=True)

    for name, case in (("periodic", periodic), ("indexed", indexed)):
        for request_args in (("--e1-budget", "1/1"), ("--e1s-budget", "1/1"),
                             ("--e1i-budget", "1/1", "--e1i-width", "1/1"),
                             ("--e1e-budget", "1/1", "--e1e-width", "1/1")):
            run_case(two, case, work, name + "-certificate-request", request_args, status=1,
                     diagnostic="fv2d: 2D cases do not support certification budgets")
    print(json.dumps({"control": "fv2d-certificate-budget-rejection", "paths": ["periodic", "indexed"]}), flush=True)



def convergence(binaries, work):
    for dimension, name in ((1, "fv1d"), (2, "fv2d")):
        case = ROOT / "cases" / HLL_CASES["fv1d" if dimension == 1 else "periodic"]
        previous = None
        for n in (64, 128, 256):
            run = run_case(binaries / name, case, work, f"convergence-{dimension}-{n}", ("--cells", str(n)))
            final = run.at_time()
            assert final.time == 0.1
            q = 1 / n
            expected = [burgers_mean(i * q, (i + 1) * q, final.time) for i in range(n)]
            error = math.fsum(
                float(row["measure"]) * abs(final.state[cell]["u"] - expected[int(float(row["x"]) * n)])
                for cell, row in run.mesh.items()
            )
            order = math.log2(previous / error) if previous is not None else None
            if order is not None and not 0.75 < order < 1.25:
                raise ValueError(f"unexpected measured {dimension}D order {order} at level {n}")
            print(json.dumps({"control": "convergence", "dimension": dimension, "n": n,
                              "time": final.time, "steps": final.step, "l1": error, "order": order}), flush=True)
            previous = error


def compatibility(baseline, candidate, revision, work):
    env = os.environ | {"CFDLEAN_REVISION": BASELINE}
    print(json.dumps({"comparison": "existing cases", "baseline": BASELINE, "candidate": revision,
                      "checked": ["exit status", "stdout", "stderr", "mesh.csv", "diagnostics.csv",
                                  "case-selected snapshots", "reference.csv when present", "run.json", "all output filenames"],
                      "runner": env.get("RUNNER_OS"), "architecture": env.get("RUNNER_ARCH")}), flush=True)
    paths = git("ls-tree", "-r", "--name-only", BASELINE, "--", "cases").decode().splitlines()
    for executable in ("fv1d", "fv2d"):
        binaries = (baseline / executable, candidate / executable)
        digests = tuple(hashlib.sha256(binary.read_bytes()).hexdigest() for binary in binaries)
        print(json.dumps({"executable": executable, "baseline_sha256": digests[0],
                          "candidate_sha256": digests[1]}), flush=True)
        for path in paths:
            if not path.endswith(".json"):
                continue
            content = git("show", f"{BASELINE}:{path}")
            if json.loads(content)["schema_version"] != (1 if executable == "fv1d" else 2):
                continue
            case = work / Path(path).name
            case.write_bytes(content)
            # The replay job bounds the full-resolution historical runs.
            replay_pair(binaries, digests, ["--case", case], path, work, env, snapshot_every=None, timeout=None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("candidate_revision")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        native_controls(args.candidate.resolve(), work)
        convergence(args.candidate.resolve(), work)
        compatibility(args.baseline.resolve(), args.candidate.resolve(), args.candidate_revision, work)
