#!/usr/bin/env python3
"""Run empirical fixed-time binary64 convergence studies with fv1d."""
import argparse
import csv
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

from run_data import Run, finite

METHODS = {"first-order": [], "muscl": ["--limiter", "minmod"], "weno-js5": ["--weno"]}
NORMS = ("l1", "l2", "linf")


def resolutions(text):
    values = [int(part) for part in text.split(",")]
    if len(values) < 2 or values[0] < 2 or any(a >= b for a, b in zip(values, values[1:])):
        raise ValueError("resolutions must be at least two strictly increasing integers >= 2")
    return values


def burgers_initial(x):
    return 0.5 + math.sin(math.tau * x)


def burgers_mean(left, right, t):
    """Integrate the smooth periodic characteristic solution over one cell."""

    def primitive(x):
        lo, hi = x - 1.5 * t, x + 0.5 * t
        for _ in range(55):
            a = (lo + hi) / 2
            if a + t * burgers_initial(a) < x:
                lo = a
            else:
                hi = a
        foot = (lo + hi) / 2
        return 0.5 * foot - math.cos(math.tau * foot) / math.tau + 0.5 * t * burgers_initial(foot)**2

    return (primitive(right) - primitive(left)) / (right - left)


def command(solver, case, n, method, target, cfl_cap, directory):
    args = [str(solver), "--model", case, str(n)]
    if case == "euler":
        args += ["--integrator", "fe", "--timestep", "adaptive", "--cfl", ".4", "--final-time", ".125"]
    else:
        speed = max(abs(burgers_initial((i + 0.5) / n)) for i in range(n))
        steps = max(1, math.ceil(target * n * speed / cfl_cap))
        if method == "weno-js5":
            # Use the driver's own face speed to reach the same target with the historical step count.
            with TemporaryDirectory() as tmp:
                probe = Path(tmp) / "probe"
                result = subprocess.run([*args, "--integrator", "fe", "--steps", "1",
                                         "--cfl", ".12", "--weno", "--output", str(probe)],
                                        text=True, capture_output=True)
                if result.returncode:
                    raise ValueError(f"N={n}: WENO timestep probe exited {result.returncode}: {result.stderr.strip()}")
                with (probe / "diagnostics.csv").open(newline="") as stream:
                    history = list(csv.DictReader(stream))
                probe_dt = finite(history[1]["dt"])
            # Put T/dt0 inside (K-1, K), leaving slack for the stage checks and rounding.
            cfl = .12 * (target / (steps - .5)) / probe_dt
            args += ["--final-time", str(target), "--timestep", "fixed", "--cfl", str(cfl)]
        else:
            cfl = target * n * speed / steps
            args += ["--steps", str(steps), "--cfl", f"{cfl:.17f}"]
    return args + METHODS[method] + ["--output", str(directory), "--snapshot-every", "1000000000"]


def validate(run, case, method, n, target):
    m = run.manifest
    if (m["model"], m["executable"], m["arithmetic_backend"], m["reconstruction"], m["limiter"]) != (
            case, "fv1d", "Float/binary64", method, "minmod" if method == "muscl" else None):
        raise ValueError(f"{run.path}: unexpected model, backend or scheme")
    mesh = m["mesh"]
    if (mesh["dimension"], mesh["kind"], mesh["domain"], mesh["boundary"], len(run.mesh)) != (
            1, "uniform", [0, 1], "periodic", n):
        raise ValueError(f"{run.path}: expected a uniform periodic unit-interval mesh of {n} cells")
    for i, cell in run.mesh.items():
        if (not math.isclose(finite(cell["measure"]), 1/n, rel_tol=1e-12, abs_tol=0)
                or not math.isclose(finite(cell["x"]), (i + 0.5)/n, rel_tol=0, abs_tol=2e-12)
                or finite(cell["y"]) != 0):
            raise ValueError(f"{run.path}: incompatible geometry at cell {i}")
    if m["initial_time"] != 0 or not math.isclose(run.times[-1], target, rel_tol=1e-12, abs_tol=0):
        raise ValueError(f"{run.path}: expected final time {target}, got {run.times[-1]}")


def reference(run, final, case):
    if case == "euler":
        if (run.manifest["parameters"].get("benchmark") != "euler-density-wave"
                or run.manifest["reference"] != "reference.csv"):
            raise ValueError(f"{run.path}: missing density-wave cell-average reference")
        return run.read_snapshot(run.path / "reference.csv", final.step).state
    n = len(run.mesh)
    return {cell: {"u": burgers_mean(cell/n, (cell+1)/n, final.time)} for cell in run.mesh}


def measurements(run, expected, final, elapsed):
    weights = {cell: finite(row["measure"]) for cell, row in run.mesh.items()}
    measure = math.fsum(weights.values())
    for variable in run.components:
        errors = {cell: abs(q[variable] - expected[cell][variable]) for cell, q in final.state.items()}
        yield {
            "resolution": len(weights), "mesh_scale": max(weights.values()), "steps": final.step,
            "final_time": final.time, "component": variable,
            "l1": math.fsum(weights[i] * e for i, e in errors.items()) / measure,
            "l2": math.sqrt(math.fsum(weights[i] * e**2 for i, e in errors.items()) / measure),
            "linf": max(errors.values()),
            "integral_drift": finite(run.history[-1]["drift_" + variable]), "runtime_seconds": elapsed,
        }


def scheme_signature(run):
    m = run.manifest
    general = tuple(m[key] for key in ("flux", "reconstruction", "limiter", "time_integrator",
                                       "timestep_policy", "arithmetic_backend", "revision"))
    parameters = {k: v for k, v in m["parameters"].items() if k not in ("cfl", "steps_planned")}
    return general + (parameters, run.components, m["cfl_limit"] if m["model"] == "euler" else None)


def study(directory, solver, case, method, sizes, target, cfl_cap, revision):
    binary_hash = hashlib.sha256(solver.read_bytes()).hexdigest()
    directory.mkdir(parents=True)
    rows, runs, previous = [], [], {}
    signature = None
    for n in sizes:
        path = directory / f"n{n}"
        args = command(solver, case, n, method, target, cfl_cap, path)
        start = time.perf_counter()
        process = subprocess.run(args, text=True, capture_output=True, env={
            **os.environ, **({"CFDLEAN_REVISION": revision} if revision else {}),
        })
        elapsed = time.perf_counter() - start
        if process.returncode:
            raise ValueError(f"N={n}: solver exited {process.returncode}: {process.stderr.strip()}")
        run = Run(path)
        validate(run, case, method, n, target)
        current_scheme = scheme_signature(run)
        if signature is None:
            signature = current_scheme
        elif signature != current_scheme:
            raise ValueError(f"N={n}: inconsistent scheme or model parameters")
        final = run.at_time()
        for row in measurements(run, reference(run, final, case), final, elapsed):
            coarse = previous.get(row["component"])
            for norm in NORMS:
                row[f"order_{norm}"] = (
                    (math.log(coarse[norm]) - math.log(row[norm]))
                    / math.log(coarse["mesh_scale"] / row["mesh_scale"])
                    if coarse and min(coarse[norm], row[norm]) > 0 else None
                )
            previous[row["component"]] = row
            rows.append(row)
        runs.append({"resolution": n, "directory": path.name, "argv": args, "revision": run.manifest["revision"],
                     "cfl_limit": run.manifest["cfl_limit"], "runtime_seconds": elapsed})
    if hashlib.sha256(solver.read_bytes()).hexdigest() != binary_hash:
        raise ValueError("the solver executable changed during the study")
    summary = {
        "format_version": 1, "interpretation": "Empirical binary64 finite-volume errors",
        "case": case, "method": method, "target_time": target,
        "burgers_cfl_cap": cfl_cap if case == "burgers" else None,
        "reference": "Euler density-wave driver cell averages" if case == "euler"
        else "Pre-shock sinusoidal Burgers characteristic cell averages",
        "solver_sha256": binary_hash, "runs": runs, "results": rows,
    }
    with (directory / "convergence.csv").open("w", newline="", encoding="utf-8") as file:
        writer = csv.DictWriter(file, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)
    (directory / "convergence.json").write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n",
                                                encoding="utf-8")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new study directory")
    parser.add_argument("--solver", type=Path, default=Path(".lake/build/bin/fv1d"))
    models = ("euler", "burgers")
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--model", choices=models, help="transitional built-in model, to be replaced by case files in amendment 3")
    source.add_argument("--case", help="deprecated built-in alias for euler or burgers")
    parser.add_argument("--method", choices=METHODS, default="first-order")
    parser.add_argument("--resolutions", type=resolutions, default="20,40,80,160")
    parser.add_argument("--time", type=finite, help="Burgers target time only (default: 0.04)")
    parser.add_argument("--cfl", type=finite, default=0.12, help="Burgers CFL cap (default: 0.12)")
    parser.add_argument("--revision", help="revision used to build the solver, if known")
    args = parser.parse_args()
    model = args.model or args.case or "euler"
    if args.case is not None:
        if model not in models:
            parser.error("--case requires a built-in model in this version")
        print(f"convergence: --case {model} is deprecated; use --model {model}", file=sys.stderr)
    if model == "euler" and args.time is not None:
        parser.error("the built-in Euler density-wave driver fixes final time at 0.125")
    target = 0.125 if model == "euler" else (0.04 if args.time is None else args.time)
    if model == "burgers" and (not 0 < target < 1/math.tau or not 0 < args.cfl <= 0.5):
        parser.error("Burgers needs a pre-shock time in (0, 1/(2*pi)) and a CFL cap in (0, 0.5]")
    try:
        rows = study(args.directory.resolve(), args.solver.resolve(), model, args.method,
                     args.resolutions, target, args.cfl, args.revision)
    except (OSError, ValueError, KeyError, TypeError, OverflowError) as error:
        parser.exit(2, f"convergence: {error}\n")
    print(f"{'N':>6}  {'component':<22} {'L1':>12} {'L2':>12} {'Linf':>12} {'L1 order':>9}")
    for r in rows:
        order = "–" if r["order_l1"] is None else f"{r['order_l1']:.3f}"
        print(f"{r['resolution']:6d}  {r['component']:<22} {r['l1']:12.5e} {r['l2']:12.5e} {r['linf']:12.5e} {order:>9}")


if __name__ == "__main__":
    main()
