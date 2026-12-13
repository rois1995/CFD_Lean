#!/usr/bin/env python3
"""Run the periodic Euler/Burgers parity studies using native fv1d and fv2d."""

import argparse
import csv
from dataclasses import dataclass
import gzip
from hashlib import sha256
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import time

from convergence import add_orders, burgers_mean, measurements
from run_data import Run, finite

ROOT = Path(__file__).resolve().parents[1]
METHODS = {
    "first": ("first-order", None, "fe", "forward-euler"),
    "muscl": ("muscl", "vanleer", "ssprk2", "ssprk2"),
    "weno": ("weno-js5", None, "ssprk3", "ssprk3"),
}
# Gauss–Legendre nodes and weights on [-1, 1], used for the transverse integral.
GAUSS8 = (
    (.1834346424956498, .3626837833783620), (.5255324099163290, .3137066458778873),
    (.7966664774136267, .2223810344533745), (.9602898564975363, .1012285362903763),
)


@dataclass(frozen=True)
class Scenario:
    model: str
    dimension: int
    smooth_case: str
    smooth_time: float
    grids: tuple[int, ...]
    video_cells: int
    video_time: float
    stride: int

    @property
    def variable(self):
        return "u" if self.model == "burgers" else "density"


SCENARIOS = {
    "burgers-1d": Scenario("burgers", 1, "burgers-sine-characteristics.json", .055,
                           (32, 64, 128, 256), 192, 2.2, 5),
    "burgers-2d": Scenario("burgers", 2, "burgers2d-sine-bj.json", .040,
                           (12, 24, 48), 40, 1.6, 2),
    "euler-1d": Scenario("euler", 1, "euler-density-wave.json", .125,
                         (32, 64, 128, 256), 192, 1.5, 5),
    "euler-2d": Scenario("euler", 2, "euler2d-density-wave.json", .120,
                         (12, 24, 48), 36, 1.25, 2),
}


def make_case(scenario, method, cells, target, cfl, video):
    case = json.loads((ROOT / "cases" / scenario.smooth_case).read_text())
    case.pop("description", None)
    case.pop("output", None)
    case.pop("constants", None)
    case["mesh"]["cells"] = cells
    reconstruction, limiter, integrator, _ = METHODS[method]
    case["scheme"] = {"reconstruction": reconstruction}
    if limiter is not None:
        case["scheme"]["limiter"] = limiter
    case["time"] = {"integrator": integrator, "policy": "adaptive", "cfl": cfl,
                    "cfl_max": 1, "final_time": target}
    sampling = {"kind": "gauss", "points": 8}
    case["initial_condition"]["sampling"] = sampling
    if scenario.model == "burgers":
        coordinate = "x" if scenario.dimension == 1 else "(x+y)"
        case["initial_condition"]["u"] = f"0.5 + sin(2*pi*{coordinate})"
    if not video:
        return case

    case.pop("exact_solution", None)
    if scenario.model == "burgers":
        expression = "0.5 + 0.45*sin(2*pi*(x-0.15))"
        if scenario.dimension == 2:
            expression = "0.55 + 0.60*exp(4*(cos(2*pi*(x-0.25))+cos(2*pi*(y-0.35))-2))"
        case["initial_condition"]["u"] = expression
    else:
        exponent = "8*(cos(2*pi*(x-0.30))-1)"
        velocity = "0.2"
        if scenario.dimension == 2:
            exponent = "6*(cos(2*pi*(x-0.30))+cos(2*pi*(y-0.42))-2)"
            velocity = ["0.25", "0.13"]
        case["initial_condition"] = {"sampling": sampling, "density": "1", "velocity": velocity,
                                     "pressure": f"1 + 0.30*exp({exponent})"}
    return case


def exact_burgers(n, dimension, t):
    """Cell means for f(x+y,t) use the 1D characteristic primitive at twice t."""
    mapped_time = dimension * t
    if not 0 <= mapped_time * math.tau < 1:
        raise ValueError("characteristic inversion requires a smooth pre-shock solution")
    if dimension == 1:
        return {i: {"u": burgers_mean(i / n, (i + 1) / n, t)} for i in range(n)}

    def diagonal_average(k):
        return math.fsum(
            .5 * weight * burgers_mean((k + .5 + node / 2) / n, (k + 1.5 + node / 2) / n, mapped_time)
            for positive, weight in GAUSS8 for node in (-positive, positive)
        )

    diagonals = [diagonal_average(k) for k in range(n)]
    return {i: {"u": diagonals[(i // n + i % n) % n]} for i in range(n * n)}


def check_run(run, scenario, case, case_path, method, revision):
    meta = run.manifest
    n = case["mesh"]["cells"]
    reconstruction, limiter, _, integrator = METHODS[method]
    expected = (scenario.model, reconstruction, limiter, integrator, "Float/binary64", revision,
                case["time"]["final_time"], sha256(case_path.read_bytes()).hexdigest())
    actual = (meta["model"], meta["reconstruction"], meta["limiter"], meta["time_integrator"],
              meta["arithmetic_backend"], meta["revision"], meta["final_time"], meta["case"]["sha256"])
    if actual != expected or run.dimension != scenario.dimension or len(run.mesh) != n**scenario.dimension:
        raise ValueError(f"unexpected completed run configuration: {actual}")
    size = 1 / n
    for i, cell in run.mesh.items():
        expected_x = (i % n + .5) * size
        expected_y = (i // n + .5) * size if scenario.dimension == 2 else 0
        geometry = [(finite(cell["x"]), expected_x), (finite(cell["y"]), expected_y),
                    (finite(cell["measure"]), size**scenario.dimension)]
        if any(not math.isclose(a, b, abs_tol=4e-15, rel_tol=0) for a, b in geometry):
            raise ValueError(f"non-Cartesian study geometry at cell {i}: {geometry}")
    if any(b <= a for a, b in zip(run.times, run.times[1:])):
        raise ValueError("the completed run contains a nonpositive timestep")


def conservation(run, final, label, method):
    results = []
    for component in run.components:
        initial = finite(run.history[0]["integral_" + component])
        integral = finite(run.history[-1]["integral_" + component])
        drift = max(abs(finite(row["drift_" + component])) for row in run.history)
        boundary_key = "boundary_rate_" + component
        boundaries = [finite(row[boundary_key]) for row in run.history if row.get(boundary_key)]
        boundary_rate = max(map(abs, boundaries), default=None)
        recomputed = math.fsum(finite(cell["measure"]) * final.state[i][component]
                               for i, cell in run.mesh.items())
        if max(drift, abs(initial - recomputed), abs(integral - recomputed)) > 5e-10 * max(1, abs(initial)):
            raise ValueError(f"{label}: periodic conservation failed for {component}")
        if boundary_rate is not None and boundary_rate != 0:
            raise ValueError(f"{label}: periodic boundary rate is nonzero for {component}")
        results.append({"run": label, "method": method, "component": component,
                        "initial_integral": initial, "final_integral": integral,
                        "recomputed_final_integral": recomputed, "final_drift": integral - initial,
                        "max_absolute_drift": drift, "max_absolute_reported_boundary_rate": boundary_rate})
    return results


def capture_frames(run, directory, scenario, final):
    steps = sorted(run.paths)
    if len(steps) < 40 or max(run.times[b] - run.times[a] for a, b in zip(steps, steps[1:])) > final.time / 35:
        raise ValueError("the video run must contain frequent snapshots through its final physical time")
    initial = run.values(run.snapshot(0), scenario.variable)
    largest_change = 0
    min_pressure = math.inf
    with gzip.open(directory / "frames.csv.gz", "wt", newline="", encoding="utf-8") as file:
        rows = csv.writer(file)
        rows.writerow(("step", "time", "cell_id", scenario.variable))
        for step in steps:
            snapshot = run.snapshot(step)
            values = run.values(snapshot, scenario.variable)
            largest_change = max(largest_change, max(abs(value - initial[i]) for i, value in values.items()))
            if scenario.model == "euler":
                min_pressure = min(min_pressure, *run.values(snapshot, "pressure").values())
            rows.writerows((step, snapshot.time, i, values[i]) for i in range(len(values)))
    if largest_change < .025 or min_pressure <= 0:
        raise ValueError(f"insufficient video evolution or nonpositive pressure: {largest_change}, {min_pressure}")
    return {"snapshots": len(steps), "max_change_from_initial": largest_change,
            "minimum_sampled_pressure": min_pressure if scenario.model == "euler" else None}


def native_run(directory, scenario, solver, revision, method, cells, cfl, label, *, video=False):
    source = directory / label
    source.mkdir()
    target = scenario.video_time if video else scenario.smooth_time
    case = make_case(scenario, method, cells, target, cfl, video)
    case_path = source / "case.json"
    case_path.write_text(json.dumps(case, indent=2) + "\n", encoding="utf-8")
    cadence = scenario.stride if video else 10**9
    print(f"{label}: {cells} cells per axis, CFL={cfl}, t={target}", flush=True)
    with TemporaryDirectory(prefix="cfdlean-parity-") as temporary:
        native = Path(temporary) / "run"
        command = [str(solver), "--case", str(case_path), "--output", str(native), "--snapshot-every", str(cadence)]
        start = time.monotonic()
        with (source / "driver.log").open("w", encoding="utf-8") as log:
            subprocess.run(command, env=os.environ | {"CFDLEAN_REVISION": revision}, stdout=log,
                           stderr=subprocess.STDOUT, check=True, timeout=3600)
        elapsed = time.monotonic() - start
        run = Run(native)
        check_run(run, scenario, case, case_path, method, revision)
        final = run.at_time()
        balances = conservation(run, final, label, method)
        for name in ("run.json", "diagnostics.csv", "mesh.csv"):
            shutil.copyfile(native / name, source / name)
        for step in (0, final.step):
            shutil.copyfile(run.paths[step], source / ("initial.csv" if step == 0 else "final.csv"))
        if video:
            video_info = capture_frames(run, source, scenario, final)
            video_info.update({"method": method, "run": label, "cells_per_axis": cells, "steps": final.step,
                               "final_time": final.time, "runtime_seconds": elapsed})
            return final, [], balances, video_info
        if scenario.model == "euler":
            if min(run.values(final, "pressure").values()) <= 0:
                raise ValueError("nonpositive Euler pressure in a smooth study")
            reference = run.read_snapshot(native / run.manifest["reference"], final.step).state
            shutil.copyfile(native / run.manifest["reference"], source / "reference.csv")
        else:
            reference = exact_burgers(cells, scenario.dimension, target)
        errors = list(measurements(run, reference, final, elapsed))
        for error in errors:
            error.update({"run": label, "method": method, "n": cells, "mesh_scale": 1 / cells, "cfl": cfl})
        return final, errors, balances, None


def write_table(path, rows):
    with path.open("w", newline="", encoding="utf-8") as file:
        writer = csv.DictWriter(file, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)


def temporal_check(coarse, fine, fine_errors, n):
    errors = {row["component"]: row["l1"] for row in fine_errors}
    results = []
    for component, error in errors.items():
        difference = math.fsum(abs(coarse.state[i][component] - fine.state[i][component])
                               for i in fine.state) / n
        results.append({"component": component, "l1_between_timesteps": difference,
                        "fine_timestep_l1_against_reference": error,
                        "fraction": difference / error if error else None})
    return results


def study(directory, scenario, solver, revision):
    directory.mkdir(parents=True, exist_ok=False)
    binary = sha256(solver.read_bytes()).hexdigest()
    convergence, conserved, videos, timesteps = [], [], [], []
    for method in METHODS:
        previous = {}
        cfl = .12 if method == "weno" else .34
        for n in scenario.grids:
            state, errors, balances, _ = native_run(directory, scenario, solver, revision,
                                                    method, n, cfl, f"smooth-{method}-{n}")
            add_orders(convergence, previous, errors)
            conserved.extend(balances)
        if method == "weno":
            fine, fine_errors, balances, _ = native_run(directory, scenario, solver, revision, method,
                                                        n, cfl / 2, f"smooth-{method}-{n}-half-cfl")
            timesteps = temporal_check(state, fine, fine_errors, n**scenario.dimension)
            conserved.extend(balances)
        _, _, balances, video = native_run(directory, scenario, solver, revision, method,
                                          scenario.video_cells, .42, f"video-{method}", video=True)
        videos.append(video)
        conserved.extend(balances)
    if sha256(solver.read_bytes()).hexdigest() != binary:
        raise ValueError("solver changed during the study")
    write_table(directory / "convergence.csv", convergence)
    write_table(directory / "conservation.csv", conserved)
    summary = {"model": scenario.model, "dimension": scenario.dimension, "variable": scenario.variable,
               "revision": revision, "solver_sha256": binary, "convergence": convergence,
               "temporal_sensitivity_at_finest_weno_grid": timesteps, "videos": videos,
               "max_absolute_integral_drift": max(row["max_absolute_drift"] for row in conserved)}
    (directory / "summary.json").write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scenario", choices=SCENARIOS)
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin-dir", type=Path, default=ROOT / ".lake/build/bin")
    parser.add_argument("--revision", default=os.environ.get("CFDLEAN_REVISION"))
    args = parser.parse_args()
    if not args.revision:
        parser.error("identify the source revision of the native executable with --revision")
    scenario = SCENARIOS[args.scenario]
    solver = args.bin_dir.resolve() / f"fv{scenario.dimension}d"
    study(args.output.resolve(), scenario, solver, args.revision)


if __name__ == "__main__":
    main()
