#!/usr/bin/env python3
"""Replay BLK-HO dispatch, failure controls, and all prior case outputs."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from replay_u1_native import replay_pair

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

from fv_parity_study import SCENARIOS, make_case
from run_data import Run


BASELINE = "0c47d758fb03d17bb4b779929f1e4900f42d5869"
REASON = "unsupported-invariant-domain-reconstruction"
BUDGETS = ("--e1-budget", "1/1", "--e1s-budget", "1/1", "--e1i-budget", "1/1", "--e1i-width", "1/1",
           "--e1e-budget", "1/1", "--e1e-width", "1/1")


def execute(binary, case, directory, label, revision, flags=(), failure=None):
    source = directory / (label + ".json")
    source.write_text(json.dumps(case, indent=2) + "\n", encoding="utf-8")
    output = directory / label
    outcome = subprocess.run([str(binary), "--case", str(source), "--output", str(output), *flags],
                             env=os.environ | {"CFDLEAN_REVISION": revision}, text=True,
                             capture_output=True, timeout=180, check=False)
    if failure:
        if not outcome.returncode or not re.search(failure, outcome.stderr):
            raise ValueError(f"{label}: expected {failure}, got status {outcome.returncode}, {outcome.stderr}")
        print(json.dumps({"control": label, "diagnostic": outcome.stderr.strip()}), flush=True)
        return None
    if outcome.returncode:
        raise ValueError(f"{label}: {outcome.stderr}")
    return Run(output)


def guarded_controls(directory, candidate, revision):
    request = directory / "guarantees.json"
    method = {"precision": 40, "width_budget": "1", "error_budget": "1"}
    request.write_text(json.dumps({"schema_version": 1,
                                   "methods": {"burgers-dyadic": method, "a-priori": {}}}),
                       encoding="utf-8")
    for name, scenario in SCENARIOS.items():
        binary = candidate / f"fv{scenario.dimension}d"
        for method in ("muscl", "weno"):
            case = make_case(scenario, method, scenario.grids[0], min(scenario.smooth_time, 0.001), 0.25, False)
            selection = {"mode": "scale" if scenario.model == "burgers" and method == "weno" else "check"}
            if scenario.model == "burgers":
                selection["bounds"] = [-0.5, 1.5]
            case["scheme"]["invariant_domain"] = selection
            label = f"{name}-{method}-certificates"
            flags = (*BUDGETS, "--guarantees", str(request)) if scenario.dimension == 1 else BUDGETS
            run = execute(binary, case, directory, label, revision, flags)
            meta = run.manifest
            for key in ("certification", "trajectory_certification", "guarantees",
                        "interval_trajectory_certification", "euler_interval_trajectory_certification"):
                assert meta[key]["status"] == "unavailable" and meta[key]["reason"] == REASON
            if scenario.dimension == 1:
                assert meta["guarantees"]["replay"] is None
                results = meta["guarantees"]["results"]
                assert results.keys() == {"burgers-dyadic", "a-priori"}
                assert all(row["status"] == "unavailable" and row["reason"] == REASON for row in results.values())
            assert meta["invariant_domain"] == selection["mode"] and "BLK-HO-PATH" in meta["exact_real_refinement"]
            print(json.dumps({"control": label, "certificate": "unavailable", "reason": REASON}), flush=True)

    scenario = SCENARIOS["burgers-1d"]
    case = make_case(scenario, "muscl", 16, 0.01, 0.25, False)
    case["scheme"]["invariant_domain"] = {"mode": "check", "bounds": [-0.5, 1.5]}
    case["scheme"]["limiter"] = "none"
    execute(candidate / "fv1d", case, directory, "unlimited-burgers", revision, failure=r"\$\.scheme\.limiter")
    case["scheme"]["limiter"] = "minmod"
    case["time"]["cfl_max"] = 1.1
    execute(candidate / "fv1d", case, directory, "unbounded-cfl", revision, failure=r"\$\.time\.cfl_max")
    case["time"]["cfl_max"] = 1.0
    case["scheme"]["invariant_domain"]["bounds"] = [0, 0.1]
    execute(candidate / "fv1d", case, directory, "invalid-initial-mean", revision,
            failure=r"step 0 stage initial cell [0-9]+: inadmissible reconstructed state")
    case["scheme"]["invariant_domain"]["bounds"] = [-0.5, 1.5]
    case["mesh"]["grading"] = {"kind": "geometric", "ratio": 1.01}
    execute(candidate / "fv1d", case, directory, "nonuniform-line", revision,
            failure=r"\$\.scheme\.invariant_domain.*uniform periodic")

    case = make_case(scenario, "weno", 32, scenario.smooth_time, 1, False)
    case["scheme"]["invariant_domain"] = {"mode": "scale", "bounds": [-0.5, 1.5]}
    execute(candidate / "fv1d", case, directory, "sample-cfl", revision,
            failure=r"step [1-9][0-9]* stage [23] cell [0-9]+ line [0-9]+ .*trace: sample CFL failure")

    cartesian = SCENARIOS["burgers-2d"]
    case = make_case(cartesian, "weno", 12, 0.001, 0.25, False)
    case["scheme"]["invariant_domain"] = {"mode": "scale", "bounds": [-0.5, 1.5]}
    case["mesh"]["shear"] = 0.01
    execute(candidate / "fv2d", case, directory, "sheared-grid", revision,
            failure=r"\$\.scheme\.invariant_domain.*zero-shear Cartesian mesh")

    scenario = SCENARIOS["euler-1d"]
    case = make_case(scenario, "muscl", 16, 0.01, 0.25, False)
    case.pop("exact_solution")
    case["scheme"].update(limiter="none", invariant_domain={"mode": "check"})
    case["initial_condition"] = {"sampling": {"kind": "center"}, "density": "1",
                                 "velocity": "if x < 0.5 then 2 else -2", "pressure": "0.001"}
    execute(candidate / "fv1d", case, directory, "strict-euler-trace", revision,
            failure=r"step 0 stage initial cell [0-9]+ line [0-9]+ .*trace: inadmissible reconstruction sample")

    oracle = subprocess.check_output(
        [sys.executable, ROOT / "benchmarks/ReviewCases/blk_ho_oracle.py"], text=True
    )
    print(json.dumps({"control": "exact-rational-oracle", "results": json.loads(oracle)}), flush=True)


def compatibility(work, baseline, candidate, revision):
    print(json.dumps({"comparison": "all pre-existing cases", "baseline": BASELINE, "candidate": revision}),
          flush=True)
    env = os.environ | {"CFDLEAN_REVISION": BASELINE}
    paths = subprocess.check_output(["git", "ls-tree", "-r", "--name-only", BASELINE, "--", "cases"],
                                    cwd=ROOT, text=True).splitlines()
    for executable, version in (("fv1d", 1), ("fv2d", 2)):
        binaries = (baseline / executable, candidate / executable)
        digests = tuple(sha256(binary.read_bytes()).hexdigest() for binary in binaries)
        print(json.dumps({"executable": executable, "baseline_sha256": digests[0],
                          "candidate_sha256": digests[1]}), flush=True)
        for path in paths:
            if not path.endswith(".json"):
                continue
            content = subprocess.check_output(["git", "show", f"{BASELINE}:{path}"], cwd=ROOT)
            if json.loads(content)["schema_version"] != version:
                continue
            case = work / Path(path).name
            case.write_bytes(content)
            replay_pair(binaries, digests, ["--case", case], path, work, env, snapshot_every=None, timeout=None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("revision")
    parser.add_argument("--controls-only", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as temporary:
        work = Path(temporary)
        guarded_controls(work, args.candidate.resolve(), args.revision)
        if not args.controls_only:
            compatibility(work, args.baseline.resolve(), args.candidate.resolve(), args.revision)
