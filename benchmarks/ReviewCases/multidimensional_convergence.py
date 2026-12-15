"""Measure nine periodic native profiles against independently averaged smooth solutions."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from functools import lru_cache
from hashlib import file_digest
import json
from math import cos, log2, pi, sin
from pathlib import Path
import subprocess
import time

from multidimensional_burgers_replay import fixture as burgers_fixture, value, write_json
from multidimensional_euler_cartesian_replay import fixture as cartesian_fixture
from multidimensional_euler_line_replay import fixture as line_fixture


TARGET = Fraction(1, 32)
METHODS = ("first-order", "muscl", "weno-js5")
GRIDS = (8, 16, 32)
FAMILIES = {"burgers": (2, burgers_fixture), "euler-line": (1, line_fixture),
            "euler-cartesian": (2, cartesian_fixture)}


def native_case(family, method, n, level):
    _, factory = FAMILIES[family]
    spec = factory(method, False) if family == "burgers" else factory(method)
    spec["mesh"]["cells"] = n
    spec["time"]["cfl"] = 2 ** (-3-level)
    spec["time"]["final_time"] = float(TARGET)
    return spec


def characteristic(s, time):
    def initial(x):
        return 3/4 + sin(2*pi*x)/16

    speed = 3*time
    lo = s - speed * 13/16
    hi = s - speed * 11/16

    def residual(root):
        return (root-s) + speed * initial(root)

    # The strict derivative bound follows from pi < 22/7 and |cos| <= 1.
    assert 1 - speed * 2 * (22/7) / 16 > 0
    assert residual(lo) <= 2e-15 and residual(hi) >= -2e-15
    for _ in range(52):
        mid = (lo + hi) / 2
        if residual(mid) < 0:
            lo = mid
        else:
            hi = mid
    assert hi-lo <= 1e-15
    return initial((lo + hi) / 2)


@lru_cache(maxsize=None)
def gauss(n):
    def recurrence(x):
        a, b = 1.0, x
        for j in range(2, n+1):
            a, b = b, ((2*j-1)*x*b - (j-1)*a)/j
        return b, n*(a - x*b)/(1-x*x)

    rule = []
    for k in range(1, n+1):
        estimate = cos(pi * (k-0.25)/(n+0.5))
        for _ in range(12):
            p, derivative = recurrence(estimate)
            estimate -= p/derivative
        p, derivative = recurrence(estimate)
        assert abs(p) < 2e-13
        rule.append((estimate/2, 1/((1-estimate*estimate)*derivative**2)))
    assert abs(sum(weight for _, weight in rule)-1) < 2e-14
    return rule


@lru_cache(maxsize=None)
def reference(family, n, points=16):
    t = float(TARGET)
    cells = []
    if family == "burgers":
        for y in range(n):
            for x in range(n):
                u = sum(w*v*characteristic(((x+0.5+a) + 2*(y+0.5+b))/n, t)
                        for a, w in gauss(points) for b, v in gauss(points))
                cells.append((u,))
        return cells

    dimension, _ = FAMILIES[family]
    vx, vy = 0.5, 0.25 if dimension == 2 else 0
    gamma = 1.4
    moment = lambda a: sin(a)/a
    attenuation = moment(pi/n) * (moment(2*pi/n) if dimension == 2 else 1)
    for y in range(n if dimension == 2 else 1):
        for x in range(n):
            phase = (x+0.5)/n - vx*t
            if dimension == 2:
                phase += 2*((y+0.5)/n - vy*t)
            rho = 1 + sin(2*pi*phase)*attenuation/16
            energy = 1/(gamma-1) + rho*(vx*vx+vy*vy)/2
            cells.append((rho, rho*vx, rho*vy, energy) if dimension == 2 else (rho, rho*vx, energy))
    return cells


def distance(a, b):
    return sum(abs(x-y) for q, r in zip(a, b, strict=True) for x, y in zip(q, r, strict=True)) / len(a)


def measure(solver, out, family, method, n, level, digest):
    folder = out / family / method / str(n) / str(level)
    folder.mkdir(parents=True)
    spec = native_case(family, method, n, level)
    case, observed = folder / "case.json", folder / "timesteps.json"
    write_json(case, spec)
    start = time.monotonic()
    run = subprocess.run([solver, "--case", case, "--md64-timesteps", observed], capture_output=True,
                         text=True, timeout=600, check=False)
    elapsed = time.monotonic() - start
    assert run.returncode == 0, (family, method, n, level, run.stdout, run.stderr)
    record = json.loads(observed.read_text())
    rows = record["steps"]
    assert record["executable_sha256"] == digest
    assert record["trace_kind"] == "md64-native-timestep-words"
    assert record["count"] == len(rows) and rows[-1]["final"] and value(record["final_time_word"]) == TARGET
    assert all(value(r["dt_word"]) > 0 for r in rows)
    # The fresh trajectory verifier compares states bitwise in full-trace CI. These
    # measurement records retain the actual final conserved words and every timestep.
    final = [tuple(float(value(w)) for w in cell) for cell in record["final"]]
    exact_time = sum(value(r["dt_word"]) for r in rows)
    error = distance(final, reference(family, n))
    return final, {"level": level, "planning_cfl": spec["time"]["cfl"], "steps": len(rows),
                   "exact_dt_sum": str(exact_time), "exact_dt_sum_minus_target": str(exact_time - TARGET),
                   "error": error, "seconds": elapsed, "case_sha256": record["case_sha256"]}


def grid_study(solver, output, family, method, n, digest):
    levels = []
    previous = None
    comparisons = []
    for level in range(7):
        final, report = measure(solver, output, family, method, n, level, digest)
        levels.append(report)
        if previous is not None:
            temporal = distance(final, previous)
            distinct = levels[-2]["steps"] != report["steps"]
            small = temporal <= 0.05 * report["error"]
            comparisons.append({"levels": [level-1, level], "delta": temporal, "distinct_steps": distinct,
                                "delta_over_spatial_error": temporal / report["error"] if report["error"] else None,
                                "accepted": distinct and small})
            if level >= 2 and distinct and small:
                break
        previous = final
    difference = distance(reference(family, n, points=12), reference(family, n, points=16))
    assert difference <= 0.01 * levels[-1]["error"], (family, method, n, "reference quadrature did not converge")
    return {"n": n, "levels": levels, "comparisons": comparisons, "status": "resolved" if comparisons[-1]["accepted"]
            else "unresolved", "reference_quadrature_difference": difference}


def study(solver, output, family, method, digest):
    grids = [grid_study(solver, output, family, method, n, digest) for n in GRIDS]
    slopes = []
    for a, b in zip(grids, grids[1:]):
        if a["status"] == b["status"] == "resolved":
            slopes.append({"from": a["n"], "to": b["n"],
                           "rate": log2(a["levels"][-1]["error"] / b["levels"][-1]["error"])})
        else:
            slopes.append({"from": a["n"], "to": b["n"], "rate": None})
    return {"family": family, "method": method, "grids": grids, "slopes": slopes}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fv1d", type=lambda p: Path(p).resolve())
    parser.add_argument("fv2d", type=lambda p: Path(p).resolve())
    parser.add_argument("output", type=Path)
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--family", choices=FAMILIES, action="append")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    solvers = {family: args.fv1d if family == "euler-line" else args.fv2d for family in FAMILIES}
    digests = {}
    for family, solver in solvers.items():
        with solver.open("rb") as binary:
            digests[family] = file_digest(binary, "sha256").hexdigest()
    cases = [(family, method) for family in (args.family or FAMILIES) for method in METHODS]

    def run(case):
        family, method = case
        record = study(solvers[family], args.output, family, method, digests[family])
        write_json(args.output / family / method / "report.json", record)
        print(f"{family}/{method}: checked", flush=True)
        return record

    with ThreadPoolExecutor(args.workers) as pool:
        records = list(pool.map(run, cases))
    write_json(args.output / "report.json", {"target": str(TARGET), "executable_sha256": digests, "studies": records})


if __name__ == "__main__":
    main()
