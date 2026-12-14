#!/usr/bin/env python3
"""Measure the legacy and opt-in reconstructed paths on the frozen BLK-HO study."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import itertools
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from fv_parity_study import GAUSS8, SCENARIOS, check_run, exact_burgers, make_case
from test_case_file import py_eval
from run_data import Run, finite


CFLS = (1/4, 1/8, 1/16)
RESIDUAL_DT = 2**-14


def characteristic_gradient(x, t):
    foot = x
    for _ in range(20):
        phase = math.tau * foot
        slope = math.tau * math.cos(phase)
        foot -= (foot + t * (0.5 + math.sin(phase)) - x) / (1 + t * slope)
    slope = math.tau * math.cos(math.tau * foot)
    return abs(slope / (1 + t * slope))


def exact_gradient(scenario, x, y, t):
    if scenario.model == "burgers":
        dimension = scenario.dimension
        return math.sqrt(dimension) * characteristic_gradient(x + y, dimension * t)
    if scenario.dimension == 1:
        return abs(math.pi / 8 * math.tau * math.cos(math.tau * (x - 2*t)))
    dx = 0.15 * math.tau * math.cos(math.tau * (x + y - 0.6*t))
    dy = dx - 0.07 * math.tau * math.sin(math.tau * (y - 0.2*t))
    return math.hypot(dx, dy)


def exact_residual(scenario, x, y, width):
    sinc = math.sin(math.pi * width) / (math.pi * width)
    if scenario.model == "euler":
        if scenario.dimension == 1:
            return -2 * math.pi / 8 * math.tau * math.cos(math.tau * x) * sinc
        return (-0.6 * 0.15 * math.tau * math.cos(math.tau * (x + y)) * sinc**2
                + 0.2 * 0.07 * math.tau * math.sin(math.tau * y) * sinc)

    # Integral of the Burgers physical flux (1/2)(1/2 + sin(2 pi x))^2.
    def flux(z):
        return (0.5 + math.sin(math.tau * z))**2 / 2

    def primitive(z):
        return 3*z/8 - math.cos(math.tau*z)/(2*math.tau) - math.sin(2*math.tau*z)/(8*math.tau)

    if scenario.dimension == 1:
        return -(flux(x + width/2) - flux(x - width/2)) / width
    center = x + y
    return -2 * (primitive(center + width) - 2*primitive(center) + primitive(center - width)) / width**2



def check_exact_reference(scenario, case):
    """Check analysis constants against the configured expressions at t=0."""
    variable = "u" if scenario.model == "burgers" else "density"
    initial = case["initial_condition"][variable]
    exact = case.get("exact_solution", {}).get(variable)
    axis_rule = tuple((signed, weight/2) for node, weight in GAUSS8 for signed in (-node, node))
    width = 1 / case["mesh"]["cells"]
    epsilon = 2**-16

    def field(x, y, t=0.0):
        return py_eval(exact if exact is not None else initial, x=x, y=y, t=t)

    def flux(x, y):
        return py_eval(initial, x=x, y=y, t=0.0)**2 / 2

    def average(x, y, t):
        if scenario.dimension == 1:
            return math.fsum(w * field(x + width*a/2, y, t) for a, w in axis_rule)
        return math.fsum(w*v * field(x + width*a/2, y + width*b/2, t)
                         for a, w in axis_rule for b, v in axis_rule)

    for x, y in ((0.21, 0.37), (0.32, 0.09), (0.74, 0.53)):
        if scenario.dimension == 1:
            y = 0.0
        dx = (field(x + epsilon, y) - field(x - epsilon, y)) / (2*epsilon)
        dy = ((field(x, y + epsilon) - field(x, y - epsilon)) / (2*epsilon)
              if scenario.dimension == 2 else 0.0)
        if not math.isclose(math.hypot(dx, dy), exact_gradient(scenario, x, y, 0), rel_tol=1e-7, abs_tol=1e-8):
            raise ValueError(f"{scenario}: gradient differs from the case expression")
        if scenario.model == "euler":
            residual = (average(x, y, epsilon) - average(x, y, -epsilon)) / (2*epsilon)
        elif scenario.dimension == 1:
            residual = (flux(x - width/2, y) - flux(x + width/2, y)) / width
        else:
            residual = math.fsum(w * (flux(x - width/2, y + width*a/2) - flux(x + width/2, y + width*a/2)
                                       + flux(x + width*a/2, y - width/2) - flux(x + width*a/2, y + width/2))
                                 for a, w in axis_rule) / width
        if not math.isclose(residual, exact_residual(scenario, x, y, width), rel_tol=1e-7, abs_tol=1e-8):
            raise ValueError(f"{scenario}: cell-averaged residual differs from the case expression")

def l1(run, scenario, numerical, expected, t):
    all_cells, away = [], []
    for i, cell in run.mesh.items():
        x, y, volume = (finite(cell[key]) for key in ("x", "y", "measure"))
        error = volume * abs(numerical[i] - expected[i])
        all_cells.append((error, volume))
        if exact_gradient(scenario, x, y, t) >= 0.1:
            away.append((error, volume))

    def average(data):
        return math.fsum(error for error, _ in data) / math.fsum(volume for _, volume in data)

    return {"l1": average(all_cells), "l1_away": average(away), "away_cells": len(away)}


def run_study(root, executables, revision, scenario_name, method, cells, opt_in, cfl):
    scenario = SCENARIOS[scenario_name]
    solver = executables / f"fv{scenario.dimension}d"
    spatial = cfl is None
    target = RESIDUAL_DT if spatial else scenario.smooth_time
    case = make_case(scenario, method, cells, target, 0.9 if spatial else cfl, False)
    if spatial:
        check_exact_reference(scenario, case)
        case["time"].update(integrator="fe", policy="fixed")
    if opt_in:
        mode = "scale" if scenario.model == "burgers" and method == "weno" else "check"
        case["scheme"]["invariant_domain"] = {"mode": mode}
        if scenario.model == "burgers":
            case["scheme"]["invariant_domain"]["bounds"] = [-0.5, 1.5]
    label = f"{scenario_name}-{method}-{cells}-{'opt-in' if opt_in else 'legacy'}-{cfl if cfl is not None else 'residual'}"
    directory = root / label
    directory.mkdir()
    case_path = directory / "case.json"
    case_path.write_text(json.dumps(case, indent=2) + "\n", encoding="utf-8")
    native = directory / "run"
    start = time.monotonic()
    try:
        with (directory / "driver.log").open("w", encoding="utf-8") as log:
            outcome = subprocess.run(
                [str(solver), "--case", str(case_path), "--output", str(native),
                 "--snapshot-every", str(10**9)],
                env=os.environ | {"CFDLEAN_REVISION": revision}, stdout=log,
                stderr=subprocess.STDOUT, timeout=9000, check=False,
            )
    except subprocess.TimeoutExpired as failure:
        raise RuntimeError(f"{label} timed out") from failure
    if outcome.returncode:
        raise RuntimeError(f"{label} exited {outcome.returncode}: {(directory / 'driver.log').read_text()[-1400:]}")
    run = Run(native)
    if not spatial:
        check_run(run, scenario, case, case_path, method, revision)
    final = run.at_time()
    variable = scenario.variable
    estimate = run.values(final, variable)
    if spatial:
        if final.step != 1 or final.time != target:
            raise ValueError(f"{label}: the affine Forward Euler residual probe requires one step")
        initial = run.values(run.at_time(0), variable)
        estimate = {i: (value - initial[i]) / target for i, value in estimate.items()}
        reference = {i: exact_residual(scenario, finite(cell["x"]), finite(cell["y"]), 1/cells)
                     for i, cell in run.mesh.items()}
    elif scenario.model == "burgers":
        reference = {i: row[variable] for i, row in exact_burgers(cells, scenario.dimension, target).items()}
    else:
        snapshot = run.read_snapshot(native / run.manifest["reference"], final.step)
        reference = run.values(snapshot, variable)
    meta = run.manifest
    summary = meta["run_summary"]
    if not spatial:
        achieved = summary["max_stage_cfl"]
        limit = case["time"]["cfl_max"]
        if not 0.75*cfl <= achieved <= min(limit + 2e-15, 1.25*cfl):
            raise ValueError(f"{label}: achieved CFL {achieved} is inconsistent with cfl={cfl}, cfl_max={limit}")
    if opt_in:
        assert meta["invariant_domain"] == mode and "BLK-HO-FE" in meta["exact_real_refinement"]
        assert meta["guarantees"]["status"] == "unavailable"
    if scenario.model == "euler":
        assert min(run.values(final, "pressure").values()) > 0
    return {"scenario": scenario_name, "method": method, "cells": cells, "opt_in": opt_in, "cfl": cfl,
            "quantity": "spatial_residual" if spatial else "full_run", "steps": final.step,
            "measured_time": 0.0 if spatial else target, "runtime_seconds": time.monotonic() - start,
            "stage_guard": "passed", "max_stage_cfl": summary["max_stage_cfl"],
            "scaled_cell_stages": summary.get("scaled_cell_stages"),
            "muscl_limited_cell_stages": summary.get("muscl_limited_cell_stages"),
            **l1(run, scenario, estimate, reference, 0.0 if spatial else target)}


def add_slopes(rows):
    key = lambda row: (row["scenario"], row["method"], row["opt_in"], row["cfl"])
    previous = {}
    for row in rows:
        prior = previous.get(key(row))
        for column in ("l1", "l1_away"):
            row[column + "_order"] = (math.log(prior[column] / row[column]) /
                                      math.log(row["cells"] / prior["cells"])
                                      if prior and prior[column] and row[column] else None)
        previous[key(row)] = row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bin", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("revision")
    parser.add_argument("--jobs", default=2, type=int)
    parser.add_argument("--scenario", choices=SCENARIOS, action="append")
    parser.add_argument("--method", choices=("muscl", "weno"), action="append")
    parser.add_argument("--smoke", action="store_true", help="use only the coarsest grid and first CFL")
    args = parser.parse_args()
    args.bin = args.bin.resolve()
    args.output = args.output.resolve()
    args.output.mkdir(parents=True)
    identity = {f"fv{dimension}d": sha256((args.bin / f"fv{dimension}d").read_bytes()).hexdigest()
                for dimension in (1, 2)}
    cases = [(name, method, cells, opt_in, cfl)
             for name, scenario in SCENARIOS.items() if not args.scenario or name in args.scenario
             for method, opt_in, cfl, cells in itertools.product(
                 args.method or ("muscl", "weno"), (False, True), (None, *(CFLS[:1] if args.smoke else CFLS)),
                 scenario.grids[:1] if args.smoke else scenario.grids)]
    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        futures = [executor.submit(run_study, args.output, args.bin, args.revision, *case) for case in cases]
        rows = [future.result() for future in futures]
    add_slopes(rows)
    report = {"revision": args.revision, "solver_sha256": identity, "spatial_derivative_dt": RESIDUAL_DT,
              "away_gradient_threshold": 0.1, "smoke": args.smoke, "results": rows}
    (args.output / "summary.json").write_text(json.dumps(report, indent=2, allow_nan=False) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
