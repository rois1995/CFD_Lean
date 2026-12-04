#!/usr/bin/env python3
"""Run empirical fixed-time binary64 convergence studies with fv1d."""
import argparse
import csv
import hashlib
import json
import math
import os
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

from run_data import Run, finite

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


def add_orders(rows, previous, values, ratio=None):
    for row in values:
        coarse = previous.get(row["component"])
        refinement = (ratio or coarse["mesh_scale"] / row["mesh_scale"]) if coarse else 0
        for norm in NORMS:
            row[f"order_{norm}"] = (
                (math.log(coarse[norm]) - math.log(row[norm])) / math.log(refinement)
                if refinement > 1 and min(coarse[norm], row[norm]) > 0 else None
            )
        previous[row["component"]] = row
        rows.append(row)


def write_report(directory, summary):
    data = json.dumps(summary, indent=2, allow_nan=False) + "\n"
    rows = summary["results"]
    with (directory / "convergence.csv").open("w", newline="", encoding="utf-8") as file:
        writer = csv.DictWriter(file, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)
    (directory / "convergence.json").write_text(data, encoding="utf-8")


def case_settings(solver, case, sizes, mode):
    digest = hashlib.sha256(case.read_bytes()).hexdigest()
    checker = solver.with_name("caseCheck")
    if not checker.is_file():
        raise ValueError(f"missing {checker}. Build caseCheck alongside fv1d.")
    # fv1d also samples any declared exact solution at time zero when loading the case.
    result = subprocess.run([checker, case, "--cells", str(sizes[0]), "--time", "0"],
                            text=True, capture_output=True)
    fixed_widths = "widths grading fixes the cell count and cannot be used in a convergence study"
    if result.returncode:
        if "$.mesh.grading.values: expected one width per cell" in result.stderr:
            raise ValueError(fixed_widths)
        raise ValueError(f"N={sizes[0]}: caseCheck exited {result.returncode}\n{result.stderr}")
    resolved = json.loads(result.stdout)
    if resolved["sha256"] != digest or resolved["mesh"]["cells"] != sizes[0]:
        raise ValueError("caseCheck did not resolve the requested case and cell count")
    grading = resolved["mesh"]["grading"]["kind"]
    if grading == "widths":
        raise ValueError(fixed_widths)
    if "steps" in resolved["time"]:
        raise ValueError("case convergence requires time.final_time because time.steps changes the final time with resolution")
    has_exact = resolved["exact_solution"] is not None
    mode = mode or ("exact" if has_exact else "self")
    if mode == "exact" and not has_exact:
        raise ValueError("--reference exact requires an exact_solution in the case file")
    if mode == "burgers-characteristics":
        fields = resolved["initial_condition"]["fields"]
        if resolved["model"]["name"] != "burgers" or "".join(fields["u"].split()) != "0.5+sin(2*pi*x)":
            raise ValueError("--reference burgers-characteristics requires Burgers with initial_condition.u = 0.5 + sin(2*pi*x)")
        if not 0 < float_word(resolved["time"]["final_time_word"]) < 1 / math.tau:
            raise ValueError("--reference burgers-characteristics requires a pre-shock time.final_time < 1/(2*pi)")
    if mode == "self":
        if grading not in ("uniform", "map"):
            raise ValueError(f"self reference requires uniform or map grading because {grading} meshes are not nested")
        if any(fine != 2 * coarse for coarse, fine in zip(sizes, sizes[1:])):
            raise ValueError("self reference requires resolutions that double at each level")
    return resolved, mode


def float_word(word):
    return struct.unpack(">d", int(word).to_bytes(8, "big"))[0]


def validate_case_run(run, settings, n, target):
    m = run.manifest
    case = m["case"]
    if case["sha256"] != settings["sha256"]:
        raise ValueError(f"N={n}: case SHA-256 differs from the validated file")
    if (m["executable"], m["arithmetic_backend"], m["model"]) != (
            "fv1d", "Float/binary64", settings["model"]["name"]):
        raise ValueError(f"N={n}: unexpected executable, model or arithmetic backend")
    mesh = m["mesh"]
    grading = settings["mesh"]["grading"]["kind"]
    if (mesh["dimension"], mesh["domain"], mesh["boundary"], len(run.mesh), case["resolved"]["grading"]) != (
            1, [0, 1], "periodic", n, grading):
        raise ValueError(f"N={n}: expected the requested periodic case mesh")
    if m["initial_time"] != 0 or run.times[-1] != target:
        raise ValueError(f"N={n}: expected final time {target!r}, got {run.times[-1]!r}")
    scheme = settings["scheme"]
    time_config = settings["time"]
    integrator = time_config["integrator"]
    policy = "adaptive-clipped" if time_config["policy"] == "adaptive" else "fixed-to-final-time"
    gamma_word = settings["model"].get("gamma_word")
    expected = (scheme["reconstruction"], scheme.get("limiter"),
                "forward-euler" if integrator == "fe" else integrator, policy,
                float_word(gamma_word) if gamma_word is not None else None)
    if (m["reconstruction"], m["limiter"], m["time_integrator"], m["timestep_policy"],
            m["parameters"].get("gamma")) != expected:
        raise ValueError(f"N={n}: scheme, integrator, policy or gamma differs from the validated case")


def restrict_to_coarse(coarse, fine, fine_state):
    restricted = {}
    for i, cell in coarse.mesh.items():
        left, right = fine.mesh[2*i], fine.mesh[2*i + 1]
        width = finite(cell["measure"])
        wl, wr = finite(left["measure"]), finite(right["measure"])
        xl, xr, xc = finite(left["x"]), finite(right["x"]), finite(cell["x"])
        if (not math.isclose(wl + wr, width, rel_tol=1e-12)
                or not math.isclose(xl - wl/2, xc - width/2, rel_tol=0, abs_tol=1e-12)
                or not math.isclose(xr + wr/2, xc + width/2, rel_tol=0, abs_tol=1e-12)):
            raise ValueError(f"{fine.path}: children of coarse cell {i} do not form a nested mesh")
        restricted[i] = {key: (wl * fine_state[2*i][key] + wr * fine_state[2*i + 1][key]) / (wl + wr)
                         for key in coarse.components}
    return restricted


def study_case(directory, solver, case, sizes, mode, revision):
    settings, mode = case_settings(solver, case, sizes, mode)
    target = float_word(settings["time"]["final_time_word"])
    binary_hash = hashlib.sha256(solver.read_bytes()).hexdigest()
    directory.mkdir(parents=True)
    rows, runs, previous = [], [], {}
    signature, provenance, coarser = None, None, None
    env = {**os.environ, **({"CFDLEAN_REVISION": revision} if revision else {})}
    for n in sizes:
        path = directory / f"N{n}"
        args = [str(solver), "--case", str(case), "--cells", str(n), "--output", str(path),
                "--snapshot-every", "1000000000"]
        start = time.perf_counter()
        process = subprocess.run(args, text=True, capture_output=True, env=env)
        elapsed = time.perf_counter() - start
        if process.returncode:
            raise ValueError(f"N={n}: solver exited {process.returncode}\n{process.stderr}")
        run = Run(path)
        validate_case_run(run, settings, n, target)
        m = run.manifest
        current = (scheme_signature(run), m["exact_real_refinement"])
        if signature is None:
            signature = current
            provenance = {key: m["case"][key] for key in ("path", "sha256", "content")}
        elif signature != current:
            raise ValueError(f"N={n}: inconsistent scheme, model parameters or exact-real refinement IDs")
        final = run.at_time()
        if mode == "exact":
            if m["reference"] != "reference.csv":
                raise ValueError(f"N={n}: missing reference.csv for exact comparison")
            expected = run.read_snapshot(path / "reference.csv", final.step).state
            add_orders(rows, previous, measurements(run, expected, final, elapsed))
        elif mode == "burgers-characteristics":
            expected = {}
            for i, cell in run.mesh.items():
                x, half = finite(cell["x"]), finite(cell["measure"]) / 2
                expected[i] = {"u": burgers_mean(x - half, x + half, final.time)}
            add_orders(rows, previous, measurements(run, expected, final, elapsed))
        else:
            if coarser is not None:
                coarse_run, coarse_final, coarse_elapsed = coarser
                expected = restrict_to_coarse(coarse_run, run, final.state)
                add_orders(rows, previous, measurements(coarse_run, expected, coarse_final, coarse_elapsed), ratio=2)
            coarser = (run, final, elapsed)
        runs.append({"resolution": n, "directory": path.name, "argv": args, "revision": m["revision"],
                     "cfl_limit": m["cfl_limit"], "cfl_max": m["parameters"]["cfl_max"],
                     "run_summary": m["run_summary"], "runtime_seconds": elapsed})
    if hashlib.sha256(solver.read_bytes()).hexdigest() != binary_hash:
        raise ValueError("the solver executable changed during the study")
    if hashlib.sha256(case.read_bytes()).hexdigest() != settings["sha256"]:
        raise ValueError("the case file changed during the study")
    summary = {
        "format_version": 1,
        "interpretation": "Empirical binary64 self-convergence" if mode == "self" else "Empirical binary64 finite-volume errors",
        "case": provenance,
        "method": settings["scheme"]["reconstruction"],
        "target_time": target,
        "burgers_cfl_cap": None,
        "reference_mode": mode,
        "reference": {
            "exact": "Case exact solution sampled by fv1d",
            "self": "Successive levels after width-weighted restriction",
            "burgers-characteristics": "Pre-shock sinusoidal Burgers characteristic cell averages",
        }[mode],
        "solver_sha256": binary_hash,
        "runs": runs,
        "results": rows,
    }
    write_report(directory, summary)
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new study directory")
    parser.add_argument("--solver", type=Path, default=Path(".lake/build/bin/fv1d"))
    parser.add_argument("--case", type=Path, required=True, metavar="FILE", help="JSON case file")
    parser.add_argument("--reference", choices=("exact", "self", "burgers-characteristics"),
                        help="case reference (defaults to exact if available, otherwise self)")
    parser.add_argument("--resolutions", type=resolutions, default="20,40,80,160")
    parser.add_argument("--revision", help="revision used to build the solver, if known")
    retired = {"--model": "model.name", "--method": "scheme.reconstruction",
               "--time": "time.final_time", "--cfl": "time.cfl"}
    for arg in sys.argv[1:]:
        flag = arg.split("=", 1)[0]
        if flag in retired:
            parser.error(f"{flag} was retired; set {retired[flag]} in the case file (docs/guides/case-files.md)")
    args = parser.parse_args()
    try:
        if str(args.case) in ("euler", "burgers") and not args.case.is_file():
            raise ValueError(f"--case requires a JSON file (docs/guides/case-files.md); no file at {args.case}")
        summary = study_case(args.directory.resolve(), args.solver.resolve(), args.case.resolve(),
                             args.resolutions, args.reference, args.revision)
        rows, mode = summary["results"], summary["reference_mode"]
        exceeded = any(run["run_summary"]["stage_cfl_above_planned"] > 0 for run in summary["runs"])
    except (OSError, ValueError, KeyError, TypeError, IndexError, OverflowError, csv.Error) as error:
        message = f"convergence: {error}"
        parser.exit(2, message if message.endswith("\n") else message + "\n")
    if mode == "self":
        print("Self-convergence: differences between successive levels after restriction to the coarse mesh.")
        if len(args.resolutions) == 2:
            print("Two levels give one difference. Use at least three doubling levels to estimate an order.")
    print(f"{'N':>6}  {'component':<22} {'L1':>12} {'L2':>12} {'Linf':>12} {'L1 order':>9}")
    for r in rows:
        order = "–" if r["order_l1"] is None else f"{r['order_l1']:.3f}"
        print(f"{r['resolution']:6d}  {r['component']:<22} {r['l1']:12.5e} {r['l2']:12.5e} {r['linf']:12.5e} {order:>9}")
    if exceeded:
        print("Note: stage CFL exceeded the planning CFL in at least one run. "
              "Use run_summary in convergence.json when interpreting the orders.")


if __name__ == "__main__":
    main()
