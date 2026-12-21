"""Compare F9 moving contacts at the frozen physical clock."""

import argparse
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path

from check_f9_installed import canonical, decoded
from f9_smooth_contact import analytic_density


def read_run(case_file, report):
    source = json.loads(case_file.read_bytes())
    envelope = json.loads(report.read_bytes())
    run = envelope["run"]
    assert envelope["kind"] == "f9-stage-v1" and envelope["schema_version"] == 1
    assert hashlib.sha256(canonical(run)).hexdigest() == envelope["trace_sha256"]
    assert run["case_sha256"] == hashlib.sha256(case_file.read_bytes()).hexdigest()
    assert run["t_final_word"] == run["steps"][-1]["next_time_word"]
    assert decoded(run["t_final_word"]) == 1/8
    assert run["integrator"] == "ssprk3" and run["dimension"] == source["schema_version"]
    assert run["correction"] == source["scheme"]["correction"]
    assert run["reconstruction"] == source["scheme"]["reconstruction"]
    assert len(run["steps"]) == source["time"]["steps"]
    dt = source["time"]["dt"]
    assert all(decoded(row["dt_word"]) == dt for row in run["steps"])
    return run, dt


def weighted_l1(left, right, volume):
    return math.fsum(v * abs(a - b) for a, b, v in zip(left, right, volume, strict=True)) / math.fsum(volume)


def summarize(suite, correction, method, spatial, first_denominator=256):
    generations = []
    for denominator in (first_denominator, 2 * first_denominator, 4 * first_denominator):
        name = f"{correction}-{method}-{denominator}"
        case = suite / f"{name}.json"
        report = suite / name / "f9-trace.json"
        if report.is_file():
            record, dt = read_run(case, report)
            assert dt == 1/denominator
            generations.append((dt, record))
    if not generations:
        return {"method": method, "correction": correction, "accepted_steps": [], "comparisons": []}

    first = generations[0][1]
    volume = [float(Fraction(v)) for v in first["reference_volumes"]]
    initial = first["initial_words"]
    dimension = first["dimension"]
    size = len(initial) if dimension == 1 else math.isqrt(len(initial))
    assert size ** dimension == len(initial)
    exact = [analytic_density(dimension, size, i, 1/8)[0] for i in range(len(initial))]
    records = []
    for dt, run in generations:
        assert run["initial_words"] == initial
        assert run["mesh_sha256"] == first["mesh_sha256"]
        assert run["executable_sha256"] == first["executable_sha256"]
        rho = [decoded(row[0]) for row in run["final_words"]]
        records.append((dt, rho, weighted_l1(rho, exact, volume), len(run["steps"])))
    comparisons = []
    for large, small in zip(records, records[1:]):
        if small[0] * 2 == large[0]:
            difference = weighted_l1(large[1], small[1], volume)
            comparisons.append({"larger_dt": large[0], "smaller_dt": small[0], "l1_difference": difference,
                                "below_spatial_tenth": None if spatial is None else difference < spatial / 10})
    return {"method": method, "correction": correction, "time": 1/8, "comparisons": comparisons,
            "accepted_steps": [{"dt": dt, "steps": n, "l1_error": e} for dt, _, e, n in records]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", type=Path)
    parser.add_argument("correction", choices=("epo", "blend"))
    parser.add_argument("method", choices=("muscl", "weno-js5"))
    parser.add_argument("--spatial-error", type=float)
    parser.add_argument("--first-denominator", type=int, default=256)
    args = parser.parse_args()
    if args.first_denominator < 8 or args.first_denominator & (args.first_denominator - 1):
        parser.error("--first-denominator must be a power of two of at least eight")
    result = summarize(args.suite, args.correction, args.method, args.spatial_error, args.first_denominator)
    print(json.dumps(result, sort_keys=True))
