"""Cross-check exact C5 controls and measure the entropy defect of the original fv1d paths."""

import argparse
import csv
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from high_order_binary64_oracle import MUSCL, euler, word_float, weno_uniform

SEEDS = ["1", "5/4", "3/2", "7/4", "3/2", "5/4", "1", "3/4"]
EPSILON = Fraction(1, 2**20)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def mass_flux(left, right):
    speed = max(abs(left), abs(right))
    return (left * left + right * right) / 4 - speed * (right - left) / 2


def energy(values, width):
    return width * sum(value * value / 2 for value in values)


def exact_faces(values, method):
    n = len(values)
    traces = []
    for i, state in enumerate(values):
        if method == "muscl":
            left = state - values[(i - 1) % n]
            right = values[(i + 1) % n] - state
            half = left * right / (left + right) if left * right > 0 else Fraction(0)
            traces.append((state - half, state + half))
        else:
            stencil = tuple(values[(i + k) % n] for k in (-2, -1, 0, 1, 2))
            traces.append((weno_uniform(stencil[::-1], EPSILON), weno_uniform(stencil, EPSILON)))
    return [
        mass_flux(traces[i][1], traces[(i + 1) % n][0])
        for i in range(n)
    ]


def sample_grid(n, asymmetric, sign, shift):
    centers = [Fraction(2 * i + 1, 2 * n) for i in range(n)]
    if asymmetric:
        states = [1 + sign * 128 * (x * (1 - x)) ** 4 * (x - Fraction(1, 2)) for x in centers]
    else:
        states = [1 + sign * 4 * (x * (1 - x)) ** 3 for x in centers]
    return states[shift:] + states[:shift]


def compare_rows(report):
    expected = {
        (method, n, asymmetric, sign, shift, c)
        for method in ("muscl", "weno")
        for n in (8, 16, 32, 64)
        for asymmetric in (False, True)
        for sign in (-1, 1)
        for shift in (0, 1)
        for c in (Fraction(1, 16), Fraction(1, 8), Fraction(1, 6))
    }
    witnesses = {}
    counts = {"muscl": 0, "weno": 0}
    for row in report["rows"]:
        method, n, asymmetric, sign, shift, c = (
            row["method"], row["n"], row["asymmetric"], int(row["sign"]), row["shift"], Fraction(row["c"])
        )
        key = (method, n, asymmetric, sign, shift, c)
        require(key in expected, f"extra or repeated case {key}")
        expected.remove(key)
        u = sample_grid(n, asymmetric, sign, shift)
        dx = Fraction(1, n)
        ratio = c / max(map(abs, u))
        require(Fraction(row["dt"]) == ratio * dx, f"wrong step for {key}")
        require(list(map(Fraction, row["input"])) == u, f"wrong input for {key}")
        faces = exact_faces(u, method)
        require(list(map(Fraction, row["faces"])) == faces, f"face mismatch for {key}")
        v = [x - ratio * (faces[i] - faces[i - 1]) for i, x in enumerate(u)]
        require(list(map(Fraction, row["output"])) == v, f"output mismatch for {key}")
        change = energy(v, dx) - energy(u, dx)
        require(Fraction(row["change"]) == change and sum(v) == sum(u), f"balance mismatch for {key}")
        require(all(
            ratio * (max(abs(x), abs(u[i - 1])) + max(abs(x), abs(u[(i + 1) % n]))) <= Fraction(1, 3)
            for i, x in enumerate(u)
        ), f"first-order CFL changed for {key}")
        if change > 0:
            counts[method] += 1
            if method not in witnesses:
                witnesses[method] = row | {"energy_before": str(energy(u, dx)), "energy_after": str(energy(v, dx))}
    require(not expected, f"missing {len(expected)} exact cases")
    require(counts == {"muscl": report["muscl_increasing"], "weno": report["weno_increasing"]},
            "counterexample counts differ from the shared profiles")
    return {"cases_per_method": 96, "increases": counts, "first_witnesses": witnesses}


def words_digest(values):
    payload = json.dumps([word_float(value) for value in values], separators=(",", ":")).encode()
    return hashlib.sha256(payload).hexdigest()


def read_csv(path):
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream))


def native_case(executable, work, method):
    output = work / method
    config_path = work / f"{method}.json"
    expression = SEEDS[-1]
    for i, value in reversed(list(enumerate(SEEDS[:-1], 1))):
        expression = f"if x < {i}/8 then ({value}) else ({expression})"
    scheme = {"flux": "rusanov", "reconstruction": method}
    if method == "muscl":
        scheme["limiter"] = "vanleer"
    if method == "weno-js5":
        scheme["weno_epsilon"] = float(EPSILON)
    config = {
        "schema_version": 1,
        "model": {"name": "burgers"},
        "scheme": scheme,
        "time": {"integrator": "fe", "policy": "fixed", "cfl": 1/8, "cfl_max": 1/2, "final_time": 1/256},
        "mesh": {"cells": 8, "grading": {"kind": "uniform"}},
        "initial_condition": {"sampling": {"kind": "center"}, "u": expression},
    }
    config_path.write_text(json.dumps(config, sort_keys=True) + chr(10))
    process = subprocess.run(
        [str(executable), "--case", str(config_path), "--output", str(output), "--snapshot-every", "1"],
        check=True, capture_output=True, text=True, timeout=90,
    )
    manifest = json.loads((output / "run.json").read_text())
    require(manifest["steps"] == 1, f"{method} failed to use exactly one timestep")
    diagnostics = read_csv(output / "diagnostics.csv")
    require([int(x["step"]) for x in diagnostics] == [0, 1], f"{method}: saved step labels")
    dt_word = float(diagnostics[1]["dt"])
    dx = Fraction(1, 8)
    dt = Fraction(dt_word)
    require(dt == Fraction(1, 256), f"{method}: wrong saved timestep")
    width_words = [float(row["measure"]) for row in read_csv(output / "mesh.csv")]
    require([Fraction(w) for w in width_words] == [dx] * 8, f"{method}: cell widths")
    snaps = []
    for i in (0, 1):
        rows = read_csv(output / "snapshots" / f"solution_{i:06}.csv")
        require([int(row["cell_id"]) for row in rows] == list(range(8)), f"{method}: snapshot cell IDs")
        snaps.append([float(row["u"]) for row in rows])
    resolved = manifest["case"]["resolved"]
    require(resolved["widths_words_sha256"] == words_digest(width_words), f"{method}: width provenance")
    require(resolved["initial_state_words_sha256"] == words_digest(snaps[0]), f"{method}: initial provenance")
    u, v = [list(map(Fraction, snap)) for snap in snaps]
    require(u == list(map(Fraction, SEEDS)), f"{method}: initial data")
    if method == "first-order":
        faces = [mass_flux(x, u[(i + 1) % len(u)]) for i, x in enumerate(u)]
        exact = [x - dt / dx * (faces[i] - faces[i - 1]) for i, x in enumerate(u)]
    else:
        exact = euler(u, dt, dx, MUSCL if method == "muscl" else "weno", EPSILON)
    native_change = energy(v, dx) - energy(u, dx)
    exact_change = energy(exact, dx) - energy(u, dx)
    defect = energy(v, dx) - energy(exact, dx)
    require(native_change == exact_change + defect, f"{method}: entropy accounting")
    return {
        "case_sha256": hashlib.sha256(config_path.read_bytes()).hexdigest(),
        "initial_words": [word_float(x) for x in snaps[0]],
        "final_words": [word_float(x) for x in snaps[1]],
        "width_words": [word_float(x) for x in width_words],
        "saved_timestep_word": word_float(dt_word),
        "exact_change": str(exact_change),
        "native_change": str(native_change),
        "arithmetic_defect": str(defect),
        "stderr": process.stderr,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=lambda x: Path(x).resolve())
    parser.add_argument("exact_report", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    # Summing the frozen 64-cell WENO fixture combines many exact denominators.
    sys.set_int_max_str_digits(65_536)
    args.destination.mkdir(parents=True, exist_ok=True)
    report = {
        "executable_sha256": hashlib.sha256(args.executable.read_bytes()).hexdigest(),
        "exact_search": compare_rows(json.loads(args.exact_report.read_text())),
        "native_observations": {
            method: native_case(args.executable, args.destination, method)
            for method in ("first-order", "muscl", "weno-js5")
        },
    }
    (args.destination / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + chr(10))


if __name__ == "__main__":
    main()
