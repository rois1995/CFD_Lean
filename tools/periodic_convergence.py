#!/usr/bin/env python3
"""Measure empirical binary64 errors of the periodic fv2d scalar benchmark."""

import argparse
import csv
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import time

from convergence import resolutions, scheme_signature
from run_data import Run, finite


FAMILIES = (("cartesian", 0), ("sheared", 0.5))
MODES = (("first", "none"), ("muscl", "none"), ("muscl", "bj"))


def study(directory, solver, sizes, revision):
    digest = hashlib.sha256(solver.read_bytes()).hexdigest()
    directory.mkdir(parents=True)
    env = os.environ | ({"CFDLEAN_REVISION": revision} if revision else {})
    results, runs = [], []
    for family, shear in FAMILIES:
        for recon, limiter in MODES:
            previous = signature = None
            for n in sizes:
                saved = directory / f"{family}-{recon}-{limiter}-n{n}"
                args = [str(solver), "--model", "scalar", "--mesh", family, "--n", str(n),
                        "--recon", recon, "--limiter", limiter, "--time", "ssprk3",
                        "--cfl", "0.25", "--final-time", "0.5",
                        "--output", str(saved), "--snapshot-every", "1000000000"]
                if family == "sheared":
                    args += ["--shear", str(shear)]
                start = time.perf_counter()
                process = subprocess.run(args, text=True, capture_output=True, env=env)
                elapsed = time.perf_counter() - start
                if process.returncode:
                    raise ValueError(f"{saved.name}: {process.stderr.strip()}")
                run = Run(saved)
                meta, mesh = run.manifest, run.manifest["mesh"]
                method = "first-order" if recon == "first" else "muscl"
                method_limiter = "bj" if limiter == "bj" else None
                if (meta["executable"], meta["model"], meta["arithmetic_backend"],
                    meta["reconstruction"], meta["limiter"], meta["time_integrator"],
                    meta["cfl_limit"], meta["initial_time"], meta["final_time"],
                    meta["parameters"]["benchmark"], meta["reference"]) != (
                    "fv2d", "scalar", "Float/binary64", method, method_limiter, "ssprk3",
                    0.25, 0, 0.5, "periodic-sine-cosine", "reference.csv"
                ):
                    raise ValueError(f"{saved.name}: inconsistent benchmark or method")
                current = scheme_signature(run)
                if signature is not None and current != signature:
                    raise ValueError(f"{saved.name}: inconsistent scheme or model parameters")
                signature = current
                h = math.hypot(1, shear) / n
                if ((mesh["kind"], mesh["boundary"], mesh["dimension"], mesh["n"],
                     mesh["shear"], len(run.mesh)) != (family, "periodic", 2, n, shear, n*n)
                        or not math.isclose(finite(mesh["edge_scale"]), h, rel_tol=1e-14)):
                    raise ValueError(f"{saved.name}: incompatible mesh")
                weights = {}
                for i, cell in run.mesh.items():
                    x, y = (i % n + 0.5) / n, (i // n + 0.5) / n
                    measure = finite(cell["measure"])
                    if (not math.isclose(measure, 1 / n**2, rel_tol=1e-14)
                            or not math.isclose(finite(cell["x"]), x + shear*y, abs_tol=1e-14)
                            or not math.isclose(finite(cell["y"]), y, abs_tol=1e-14)):
                        raise ValueError(f"{saved.name}: incompatible geometry at cell {i}")
                    weights[i] = measure
                final = run.at_time()
                reference = run.read_snapshot(saved / meta["reference"], final.step)
                error = {i: abs(state["u"] - reference.state[i]["u"]) for i, state in final.state.items()}
                row = {
                    "mesh": family, "shear": shear, "reconstruction": recon, "limiter": limiter,
                    "n": n, "edge_scale": h, "steps": final.step, "time": final.time,
                    "l1": math.fsum(weights[i] * e for i, e in error.items()), "linf": max(error.values()),
                    "integral_drift": finite(run.history[-1]["drift_u"]),
                }
                for norm in ("l1", "linf"):
                    row[f"order_{norm}"] = (
                        (math.log(previous[norm]) - math.log(row[norm])) /
                        math.log(previous["edge_scale"] / h)
                        if previous and min(previous[norm], row[norm]) > 0 else None
                    )
                results.append(row)
                runs.append({"directory": saved.name, "argv": args, "revision": meta["revision"],
                             "runtime_seconds": elapsed})
                previous = row
                print(f"{saved.name}: L1 {row['l1']:.6g}, Linf {row['linf']:.6g}", flush=True)
    if hashlib.sha256(solver.read_bytes()).hexdigest() != digest:
        raise ValueError("the solver executable changed during the study")
    with (directory / "convergence.csv").open("w", newline="", encoding="utf-8") as file:
        writer = csv.DictWriter(file, fieldnames=results[0])
        writer.writeheader()
        writer.writerows(results)
    summary = {"format_version": 1, "interpretation": "Empirical binary64 finite-volume errors",
               "reference": "Closed-form periodic sine-cosine cell means from fv2d",
               "solver_sha256": digest, "runs": runs, "results": results}
    (directory / "convergence.json").write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n",
                                                encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new study directory")
    parser.add_argument("--solver", type=Path, default=Path(".lake/build/bin/fv2d"))
    parser.add_argument("--resolutions", type=resolutions, default=[16, 32, 64, 128])
    parser.add_argument("--revision", help="source revision used to build the solver")
    args = parser.parse_args()
    try:
        study(args.directory.resolve(), args.solver.resolve(), args.resolutions, args.revision)
    except (OSError, ValueError, KeyError) as error:
        parser.exit(2, f"{error}\n")


if __name__ == "__main__":
    main()
