#!/usr/bin/env python3
"""Measure empirical exact-reference or nested-grid errors for a periodic 2D case."""

import argparse
import csv
import hashlib
import json
import math
import os
from pathlib import Path
import struct
import subprocess
import time

from convergence import float_word, resolutions, scheme_signature
from run_data import Run, finite


def study(directory, solver, source, sizes, revision):
    digest = hashlib.sha256(solver.read_bytes()).hexdigest()
    case_digest = hashlib.sha256(source.read_bytes()).hexdigest()
    checked = subprocess.run([solver.with_name("caseCheck"), source, "--cells", str(sizes[0]), "--time", "0"],
                             text=True, capture_output=True)
    if checked.returncode:
        raise ValueError(checked.stderr.strip())
    settings = json.loads(checked.stdout)
    if settings["schema_version"] != 2 or settings["sha256"] != case_digest:
        raise ValueError("expected a schema version 2 periodic case from caseCheck")
    nested = settings["exact_solution"] is None and settings["model"]["name"] == "burgers"
    if not nested and settings["exact_solution"] is None:
        raise ValueError("periodic convergence requires exact_solution")
    if nested and any(b != 2 * a for a, b in zip(sizes, sizes[1:])):
        raise ValueError("Burgers self-comparison requires successive resolution doublings")
    if "final_time_word" not in settings["time"]:
        raise ValueError("periodic convergence requires time.final_time")
    target = float_word(settings["time"]["final_time_word"])
    shear = float_word(settings["mesh"]["shear_word"])

    directory.mkdir(parents=True)
    env = os.environ | ({"CFDLEAN_REVISION": revision} if revision else {})
    results, runs = [], []
    signature = provenance = coarse = None
    for n in sizes:
        saved = directory / f"N{n}"
        args = [str(solver), "--case", str(source), "--cells", str(n),
                "--output", str(saved), "--snapshot-every", "1000000000"]
        start = time.perf_counter()
        process = subprocess.run(args, text=True, capture_output=True, env=env)
        elapsed = time.perf_counter() - start
        if process.returncode:
            raise ValueError(f"N={n}: {process.stderr.strip()}")
        run = Run(saved)
        meta, mesh = run.manifest, run.manifest["mesh"]
        if (meta["executable"], meta["model"], meta["arithmetic_backend"], meta["final_time"],
            meta["reference"], meta["case"]["sha256"]) != (
            "fv2d", settings["model"]["name"], "Float/binary64", target, None if nested else "reference.csv", case_digest
        ):
            raise ValueError(f"N={n}: inconsistent case, solver or target time")
        if (mesh["dimension"], mesh["kind"], mesh["boundary"], mesh["n"], mesh["shear"], len(run.mesh)) != (
            2, "periodic-2d", "periodic", n, shear, n*n
        ):
            raise ValueError(f"N={n}: inconsistent periodic mesh")
        current = scheme_signature(run)
        if signature is None:
            signature = current
            provenance = {key: meta["case"][key] for key in ("path", "sha256", "content")}
        elif signature != current:
            raise ValueError(f"N={n}: inconsistent scheme or model parameters")

        q = 1 / n
        h = finite(mesh["edge_scale"])
        if not math.isclose(h, math.hypot(1, shear) * q, rel_tol=1e-14):
            raise ValueError(f"N={n}: incompatible edge scale")
        weights = {}
        for i, cell in run.mesh.items():
            xi, y = (i % n + 0.5) * q, (i // n + 0.5) * q
            measure = finite(cell["measure"])
            if (not math.isclose(measure, q*q, rel_tol=1e-14)
                    or not math.isclose(finite(cell["x"]), xi + shear*y, abs_tol=1e-14)
                    or not math.isclose(finite(cell["y"]), y, abs_tol=1e-14)):
                raise ValueError(f"N={n}: incompatible geometry at cell {i}")
            weights[i] = measure
        final = run.at_time()
        row = {
            "mesh": "sheared" if shear else "cartesian", "shear": shear,
            "reconstruction": meta["reconstruction"], "limiter": meta["limiter"],
            "n": n, "edge_scale": h, "steps": final.step, "time": final.time,
            "l1": None, "linf": None,
            "integral_drift": finite(run.history[-1]["drift_u"]),
        }
        if nested:
            fine = (row, final.state, weights)
            if coarse is not None:
                row, state, coarse_weights = coarse
                def restrict(i):
                    y, x = divmod(i, row["n"])
                    children = [(2*y + dy)*n + 2*x + dx for dy in (0, 1) for dx in (0, 1)]
                    return (math.fsum(weights[j] * final.state[j]["u"] for j in children)
                            / math.fsum(weights[j] for j in children))
                errors = {i: abs(value["u"] - restrict(i)) for i, value in state.items()}
                record_errors(results, row, coarse_weights, errors)
            coarse = fine
        else:
            reference = run.read_snapshot(saved / meta["reference"], final.step)
            errors = {i: abs(value["u"] - reference.state[i]["u"]) for i, value in final.state.items()}
            record_errors(results, row, weights, errors)
        clock = b"".join(struct.pack(">dd", finite(r["time"]), finite(r["dt"])) for r in run.history)
        runs.append({"directory": saved.name, "argv": args, "revision": meta["revision"],
                     "runtime_seconds": elapsed, "run_summary": meta["run_summary"],
                     "mesh_csv_sha256": hashlib.sha256((saved / "mesh.csv").read_bytes()).hexdigest(),
                     "time_dt_words_sha256": hashlib.sha256(clock).hexdigest()})

    if hashlib.sha256(solver.read_bytes()).hexdigest() != digest:
        raise ValueError("the solver executable changed during the study")
    if hashlib.sha256(source.read_bytes()).hexdigest() != case_digest:
        raise ValueError("the case file changed during the study")
    with (directory / "convergence.csv").open("w", newline="", encoding="utf-8") as file:
        writer = csv.DictWriter(file, fieldnames=results[0])
        writer.writeheader()
        writer.writerows(results)
    summary = {"format_version": 1, "interpretation": "Empirical binary64 finite-volume errors",
               "case": provenance, "reference": ("Volume-weighted restriction from the next finer mesh"
                                                   if nested else "Case exact solution sampled by fv2d"),
               "solver_sha256": digest, "runs": runs, "results": results}
    (directory / "convergence.json").write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n",
                                                encoding="utf-8")


def record_errors(results, row, weights, errors):
    row["l1"] = math.fsum(weights[i] * e for i, e in errors.items())
    row["linf"] = max(errors.values())
    previous = results[-1] if results else None
    for norm in ("l1", "linf"):
        row[f"order_{norm}"] = (
            (math.log(previous[norm]) - math.log(row[norm])) /
            math.log(previous["edge_scale"] / row["edge_scale"])
            if previous and min(previous[norm], row[norm]) > 0 else None
        )
    results.append(row)
    print(f"N={row['n']}: L1 {row['l1']:.6g}, Linf {row['linf']:.6g}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new study directory")
    parser.add_argument("--case", type=Path, required=True, metavar="FILE")
    parser.add_argument("--solver", type=Path, default=Path(".lake/build/bin/fv2d"))
    parser.add_argument("--resolutions", type=resolutions, default=[16, 32, 64, 128])
    parser.add_argument("--revision", help="source revision used to build the solver")
    args = parser.parse_args()
    try:
        study(args.directory.resolve(), args.solver.resolve(), args.case.resolve(), args.resolutions, args.revision)
    except (OSError, ValueError, TypeError, KeyError) as error:
        parser.exit(2, f"{error}\n")


if __name__ == "__main__":
    main()
