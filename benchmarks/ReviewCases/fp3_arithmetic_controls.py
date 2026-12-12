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
    # The FE majorant includes the unperturbed Burgers product B*B, and propagates
    # its peak. Thus a passing FE guard implies B < 2**512. Both sums of weights
    # are <= 1, giving this conservative upper bound for both blend peaks.
    maximum_after_fe = (1 + UNIT) * 2**512 + 2 * HALF_SUBNORMAL
    if not (MAX_FINITE < 2**1024 and a + b <= 1 and c + d <= 1
            and all(0 <= weight <= 1 for weight in (a, b, c, d)) and maximum_after_fe < MAX_FINITE):
        raise ValueError("failed to establish the ordered-guard dominance")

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
        "one_word_timestep_rejection": {"cap_word": str(cap_word), "timestep_word": str(first_dt_word), "step": 1},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("native_replay", type=Path)
    args = parser.parse_args()
    print(json.dumps(controls(json.loads(args.native_replay.read_bytes())), indent=2, sort_keys=True))
