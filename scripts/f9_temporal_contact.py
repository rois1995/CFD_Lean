"""Compare F9 moving contacts at the frozen physical clock."""

import argparse
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path

from check_f9_installed import canonical, decoded
from f9_smooth_contact import analytic_density


COMPACT = "f9-stage-compact-v1"
# The four FE inputs and visit bytes are pinned by the compact resource freeze.
COMPACT_SCALES = {
    ("epo", "muscl"): (0.012822841765934007,
        "4663bc89ddc9bc4566138542e564ede014f0a56b7375ec16068bcf09119982f4",
        "121d28318e21825c77393fe9fafdb16ebb4cfe67572c32d7910d1db9d4dda243"),
    ("epo", "weno-js5"): (0.003236961408584897,
        "68ff84e1da1d9cd55d6a0ee25488ac96c6967867ba9ac4e20c54327af03f1808",
        "c6d8d583c53fd2d511a638aede9c5f21a91cedf4f559e0ab2f7a059d8e33a00b"),
    ("blend", "muscl"): (0.059071627522112105,
        "4ec4889275ba5d83312a57ee35b162d169f19e83b0c0d68c4ae8aa5fdedf7c24",
        "13240a631f194bae573f9d385f944d481b95d0eba40138ec3efae5e4dccf4a40"),
    ("blend", "weno-js5"): (0.05885248584361908,
        "3270cb93ead134fda7009fa52a611aceed91d397fb560512226e4fd2cf882267",
        "1145807802582ab5a1405d4aeee8cc6dd5fa7b07c7b7aa1598ad9f3df9fd80ab"),
}


def verify_receipt(directory, kind):
    status = json.loads((directory/"replay-status.json").read_bytes())
    assert (status["status"], status["kind"], status["level"], status["guarantee"]) == (
        "verified", kind, "binary64-replay", False)


def read_run(case_file, report, kind="f9-stage-v1"):
    source = json.loads(case_file.read_bytes())
    envelope = json.loads(report.read_bytes())
    run = envelope["run"]
    assert envelope["kind"] == kind and envelope["schema_version"] == 1
    if kind == COMPACT:
        assert source["evidence"]["kind"] == kind
        verify_receipt(report.parent, kind)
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


def legacy_epo_scale_stage(stage):
    cells = []
    receipt = stage["epo_stage_checks"]
    for row in receipt["cells"]:
        budget = row["budget_residual"]
        assert set(budget) == {"lower", "upper", "precision_bits", "witness", "identity_id"}
        assert budget["witness"] == "outward-interval" and budget["identity_id"] is None
        assert type(budget["precision_bits"]) is int
        assert budget["precision_bits"] == row["precision_bits"]
        bounds = {"lower": budget["lower"], "upper": budget["upper"]}
        cells.append(row | {"budget_residual": bounds})
    return stage | {"epo_stage_checks": receipt | {"cells": cells}}


def compact_scale(suite, correction, method, trajectory):
    scale, case_sha, stage_sha = COMPACT_SCALES[correction, method]
    directory = suite/f"{correction}-{method}-scale"
    verify_receipt(directory, "f9-stage-v1")
    case = directory/"case.json"
    envelope = json.loads((directory/"f9-trace.json").read_bytes())
    assert envelope["kind"] == "f9-stage-v1" and envelope["schema_version"] == 1
    run = envelope["run"]
    assert run["case_sha256"] == case_sha == hashlib.sha256(case.read_bytes()).hexdigest()
    assert envelope["trace_sha256"] == hashlib.sha256(canonical(run)).hexdigest()
    assert run["executable_sha256"] == trajectory["executable_sha256"]
    assert run["mesh_sha256"] == trajectory["mesh_sha256"] and run["initial_words"] == trajectory["initial_words"]
    assert run["dimension"] == 2 and run["integrator"] == "forward-euler"
    assert run["correction"] == correction and run["reconstruction"] == method
    step, = run["steps"]
    stage, = step["stages"]
    observed = hashlib.sha256(canonical(stage)).hexdigest()
    if observed != stage_sha and correction == "epo":
        from check_f9_epo import inspect

        inspect(json.loads(case.read_bytes()), run)
        observed = hashlib.sha256(canonical(legacy_epo_scale_stage(stage))).hexdigest()
    assert observed == stage_sha
    return scale


def weighted_l1(left, right, volume):
    return math.fsum(v * abs(a - b) for a, b, v in zip(left, right, volume, strict=True)) / math.fsum(volume)


def summarize(suite, correction, method, spatial, first_denominator=256, compact=False):
    if compact and (spatial is not None or first_denominator != 256):
        raise ValueError("compact comparisons use only the frozen 8×8 scales and denominators")
    generations = []
    for denominator in (first_denominator, 2 * first_denominator, 4 * first_denominator):
        name = f"{correction}-{method}-{denominator}"
        case = suite / f"{name}.json"
        report = suite / name / "f9-trace.json"
        if report.is_file():
            record, dt = read_run(case, report, COMPACT if compact else "f9-stage-v1")
            assert dt == 1/denominator
            generations.append((dt, record))
    if not generations:
        return {"method": method, "correction": correction, "accepted_steps": [], "comparisons": []}

    first = generations[0][1]
    if compact:
        spatial = compact_scale(suite, correction, method, first)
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
    result = {"method": method, "correction": correction, "time": 1/8, "comparisons": comparisons,
              "accepted_steps": [{"dt": dt, "steps": n, "l1_error": e} for dt, _, e, n in records]}
    return result | {"kind": COMPACT, "scaled_initial_residual_error": spatial} if compact else result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", type=Path)
    parser.add_argument("correction", choices=("epo", "blend"))
    parser.add_argument("method", choices=("muscl", "weno-js5"))
    parser.add_argument("--spatial-error", type=float)
    parser.add_argument("--first-denominator", type=int, default=256)
    parser.add_argument("--compact", action="store_true")
    args = parser.parse_args()
    if args.first_denominator < 8 or args.first_denominator & (args.first_denominator - 1):
        parser.error("--first-denominator must be a power of two of at least eight")
    if args.compact and (args.spatial_error is not None or args.first_denominator != 256):
        parser.error("--compact uses the frozen 8×8 scales and denominators")
    result = summarize(args.suite, args.correction, args.method, args.spatial_error, args.first_denominator, args.compact)
    print(json.dumps(result, sort_keys=True))
