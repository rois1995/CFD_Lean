"""Independent exact guard and coefficient controls for the hosted FP3 replay."""

import argparse
from fractions import Fraction as Q
import json
from pathlib import Path

from contracts_manifest_replay import decoded
from fp2_fe_oracle import HALF_SUBNORMAL, MAX_FINITE, UNIT
from fp3_ssprk3_oracle import COEFF_WORDS, blend_majorant, stage_majorants


def controls(replay):
    report = replay["common_ssprk3"]["internal"]
    first_dt_word = int(report["replay"]["steps"][0]["dt_word"])
    width = decoded(int(report["replay"]["width_word"]))
    time = decoded(first_dt_word)
    amplitude = Q(report["results"]["a-priori"]["B"])
    words = replay["compiled_coefficient_words"]
    if tuple(words) != COEFF_WORDS:
        raise ValueError("unexpected compiled SSPRK3 coefficients")
    a, b, c, d = (decoded(int(word, 16)) for word in words)
    bounds = stage_majorants(amplitude, width, time)
    D, R2, R3 = (bounds["stage_allowances"][key] for key in ("e1", "r2", "r3"))
    correction = amplitude * (abs(Q(1, 3) - c) + abs(Q(2, 3) - d))
    if correction != amplitude / 2**54 or bounds["local_allowance"] != Q(2, 3) * (D / 2 + R2 + D) + R3 + correction:
        raise ValueError("the SSPRK3 local bound must account for the decoded final coefficients once")

    least_subnormal = float.fromhex("0x0.0000000000001p-1022")
    half_product = Q.from_float(least_subnormal) / 2
    rounded = Q.from_float(0.5 * least_subnormal + 0.0)
    if half_product != HALF_SUBNORMAL or rounded != 0:
        raise ValueError("the binary64 half-subnormal halfway case must round to zero")
    if abs(half_product - rounded) > blend_majorant(2 * HALF_SUBNORMAL, Q(1, 2), 0)[0]:
        raise ValueError("the product underflow allowance must cover the half-subnormal error")

    if not all(blend_majorant(MAX_FINITE, *weights)[1] > MAX_FINITE for weights in ((a, b), (c, d))):
        raise ValueError("the isolated middle and final blend guards must both reject MAX_FINITE")
    # Every constructor passes max(inherited, pre_rounding) to its result. The
    # first cell product therefore supplies a lower bound B² for the final FE
    # peak, regardless of T/d. Both blend operands are bounded by B through the
    # trajectory retention premise. For |a| + |b| <= 1 their pre-addition peak
    # is at most (1 + u) B + 2η and each product peak is at most max(1, B).
    threshold = Q(2**512)
    maximum_after_fe = (1 + UNIT) * threshold + 2 * HALF_SUBNORMAL
    if not (MAX_FINITE < threshold**2 and a + b <= 1 and c + d <= 1
            and all(0 <= weight <= 1 for weight in (a, b, c, d)) and maximum_after_fe < MAX_FINITE):
        raise ValueError("failed to establish the ordered-guard dominance")
    controls_at_peak = (
        ("common run", amplitude, width, time, True),
        ("large finite FE stage", threshold / 4, MAX_FINITE, Q(0), True),
        ("largest binary64 word below 2^512", threshold - 2**459, MAX_FINITE, Q(0), False),
        ("2^512 product overflow", threshold, MAX_FINITE, Q(0), False),
        ("single subnormal width", Q(1), 2 * HALF_SUBNORMAL, Q(0), False),
        ("oversized timestep despite finite initial product", Q(1), Q(1), Q(MAX_FINITE), False),
    )
    peak_controls = {}
    for label, envelope, dx, cap, expected in controls_at_peak:
        peaks = stage_majorants(envelope, dx, cap)["operation_peaks"]
        passes = peaks["euler"] <= MAX_FINITE
        if passes != expected or peaks["euler"] < envelope**2:
            raise ValueError(f"incorrect independent FE peak for {label}")
        if passes and not all(peaks[key] <= maximum_after_fe for key in ("middle_blend", "final_blend")):
            raise ValueError(f"a blend exceeded the FE-implied peak for {label}")
        peak_controls[label] = dict(fe_passes=passes, both_blends_pass=all(
            peaks[key] <= MAX_FINITE for key in ("middle_blend", "final_blend")))

    cap_word = first_dt_word - 1
    cap = decoded(cap_word)
    if not (0 <= cap < time and cap_word + 1 == first_dt_word):
        raise ValueError("the cap must be the immediate binary64 predecessor of the saved timestep")
    if replay["outcomes"]["cap below first saved timestep"] != {
        "status": "rejected", "reason": "timestep-cap", "first_rejection": 1, "prefixes": [],
    }:
        raise ValueError("the compiled one-word timestep control did not reject at step one")
    return {
        "final_coefficient_defect": str(correction),
        "half_subnormal_product_rounded_to_zero": True,
        "isolated_middle_peak_rejects_max_finite": True,
        "isolated_final_peak_rejects_max_finite": True,
        "fe_peak_pass_implies_both_blend_peaks_pass": True,
        "stage_majorant_peak_controls": peak_controls,
        "one_word_timestep_rejection": {"cap_word": str(cap_word), "timestep_word": str(first_dt_word), "step": 1},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("native_replay", type=Path)
    args = parser.parse_args()
    print(json.dumps(controls(json.loads(args.native_replay.read_bytes())), indent=2, sort_keys=True))
