"""Compare the FP3 rational budgets with the existing SSPRK3 driver observations."""

import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
import tempfile

from contracts_manifest_replay import B, INTERVAL, S, SHADOW, decoded, fixture, invoke, require
from e1p_propagation_oracle import step as exact_fe
from e1w_b_burgers_oracle import COEFF_WORDS, exact_step
from fp2_fe_oracle import HALF_SUBNORMAL, MAX_FINITE, UNIT, forward_majorant
from u5_shadow_burgers_oracle import DT, DX, INITIAL, STEPS, observations


def blend_majorant(amplitude, a, b):
    """Bound each rounded product separately before bounding the addition."""
    products = [abs(coeff) * amplitude for coeff in (a, b)]
    multiplication_error = UNIT * sum(products) + 2 * HALF_SUBNORMAL
    sum_peak = sum(products) + multiplication_error
    return multiplication_error + UNIT * sum_peak, max(amplitude, abs(a), abs(b), sum_peak)


def stage_majorants(amplitude, width, time_cap):
    a, b, c, d = (decoded(int(word, 16)) for word in COEFF_WORDS)
    _, defect, peak = forward_majorant(amplitude, width, time_cap)
    middle, middle_peak = blend_majorant(amplitude, a, b)
    final, final_peak = blend_majorant(amplitude, c, d)
    coefficient_error = amplitude * (abs(Q(1, 3) - c) + abs(Q(2, 3) - d))
    return {
        "stage_allowances": dict(e1=defect, e2=defect, r2=middle, e3=defect, r3=final),
        "operation_peaks": dict(euler=peak, middle_blend=middle_peak, final_blend=final_peak),
        "stage_growth": 3 * defect + middle + final,
        "local_allowance": Q(2, 3) * ((2 * defect) / 4 + middle + defect) + final + coefficient_error,
    }


def check_apriori_prefixes(row, width, initial, schedule):
    """Check all serialized majorants before comparing the three methods to the exact path."""
    amplitude, cap, budget = (Q(row[key]) for key in ("B", "T", "budget"))
    cells, limit = row["N"], row["K"]
    initial_radius = max(map(abs, initial))
    if (row["status"], row["integrator"], row["norm"], Q(row["B₀"]), Q(row["d"]), cells) != (
            "accepted", "ssprk3", "weighted-l1", initial_radius, width, len(initial)):
        raise ValueError("SSPRK3 scope or initial-state fields differ from the saved words")
    majorants = stage_majorants(amplitude, width, cap)
    for field in ("stage_allowances", "operation_peaks"):
        if {name: Q(value) for name, value in row[field].items()} != majorants[field]:
            raise ValueError(f"{field} differs from the independent SSPRK3 majorants")
    for field in ("stage_growth", "local_allowance"):
        if Q(row[field]) != majorants[field]:
            raise ValueError(f"{field} differs from the independent SSPRK3 majorants")
    premises = (
        len(schedule) <= limit,
        all(0 <= step <= cap for step in schedule),
        all(peak <= MAX_FINITE for peak in majorants["operation_peaks"].values()),
        4 * amplitude * cap <= width,
        initial_radius + limit * majorants["stage_growth"] <= amplitude,
    )
    if not all(premises):
        raise ValueError("saved SSPRK3 trace does not satisfy the a priori premises")
    bounds = [k * cells * width * majorants["local_allowance"] for k in range(len(schedule) + 1)]
    if row["prefixes"] != [
        {"prefix": k, "weighted_l1_upper_bound": str(bound)} for k, bound in enumerate(bounds)
    ] or any(bound > budget for bound in bounds):
        raise ValueError("serialized SSPRK3 prefix bounds differ from the independent formula")
    return bounds


def qualifies(amplitude, width, time_cap, initial, horizon, growth, peak):
    return (peak <= MAX_FINITE and 4 * amplitude * time_cap <= width
            and initial + horizon * growth <= amplitude)


def mix(a, left, b, right):
    return [a * x + b * y for x, y in zip(left, right, strict=True)]


def l1(left, right):
    return sum(abs(x - y) for x, y in zip(left, right, strict=True))


def check(executable, revision):
    with tempfile.TemporaryDirectory() as work:
        result = invoke(executable, revision, Path(work), fixture("ssprk3"),
                        {B: INTERVAL, S: SHADOW, "a-priori": {}})["guarantees"]
    return check_observations(result)


def hexadecimal_fraction(value):
    """Emit the complete rational without decimal conversion of large integers."""
    return {"numerator": hex(value.numerator), "denominator": hex(value.denominator)}


def check_observations(result, *, issued=False, external=False):
    expected = observations("ssprk3", external)
    prior = result["results"]["a-priori"]
    if not issued:
        require(prior["status"] == "unavailable", "FP3 native issuance must stay unavailable")
    dyadic, shadow = result["results"][B], result["results"][S]
    require(dyadic["status"] == shadow["status"] == "accepted", "qualified comparison methods rejected")
    require([[list(map(int, row)) for row in frame] for frame in shadow["stage_words"]] == expected["words"],
            "observed SSPRK3 stages differ from the independent binary64 replay")

    a, b, c, e = (decoded(int(word, 16)) for word in COEFF_WORDS)
    require(a == Q(3, 4) and b == Q(1, 4) and c + e == 1 - Q(1, 2**54), "coefficient words")
    envelope, initial_max = Q(17, 16), Q(1)
    majorants = stage_majorants(envelope, DX, DT)
    defect, middle, final = (majorants["stage_allowances"][stage] for stage in ("e1", "r2", "r3"))
    growth, budget = (majorants[key] for key in ("stage_growth", "local_allowance"))
    max_peak = max(majorants["operation_peaks"].values())
    require(qualifies(envelope, DX, DT, initial_max, STEPS, growth, max_peak), "common SSPRK3 guard")
    require(not qualifies(envelope, DX, DX * Q(2, 5) / envelope, initial_max, STEPS, growth, max_peak),
            "CFL control")
    require(not qualifies(initial_max, DX, DT, initial_max, STEPS, growth, max_peak), "no-margin control")
    require(not qualifies(envelope, DX, DT, initial_max, STEPS, growth, blend_majorant(MAX_FINITE, 1, 1)[1]),
            "blend overflow control")
    least_subnormal = float.fromhex("0x0.0000000000001p-1022")
    rounded = Q.from_float(0.5 * least_subnormal + 0.0)
    exact_blend = Q.from_float(least_subnormal) / 2
    require(rounded == 0 and exact_blend == HALF_SUBNORMAL
            and abs(rounded - exact_blend) <= blend_majorant(2 * HALF_SUBNORMAL, Q(1, 2), 0)[0],
            "half-subnormal product and rounded blend")

    replay = result["replay"]
    old_words = replay["initial_words"]
    exact = list(map(Q, INITIAL))
    require(list(map(decoded, old_words)) == exact and decoded(replay["width_word"]) == DX, "initial data or width")
    require(len(replay["steps"]) == STEPS, "common SSPRK3 prefix count")
    if issued:
        apriori_bounds = check_apriori_prefixes(
            prior, DX, list(map(decoded, old_words)), [decoded(saved["dt_word"]) for saved in replay["steps"]]
        )
    for method in (dyadic, shadow):
        prefixes = method["prefixes"]
        require(len(prefixes) == STEPS + 1 and prefixes[0]["prefix"] == 0
                and Q(prefixes[0]["weighted_l1_upper_bound"]) == 0, "SSPRK3 zero prefix")
    exact_errors = [hexadecimal_fraction(Q(0))]
    for k, (saved, words) in enumerate(zip(replay["steps"], expected["words"], strict=True), 1):
        require(saved["prefix"] == k and saved["input_words"] == old_words
                and list(map(int, saved["output_words"])) == words[-1], "saved SSPRK3 callback binding")
        require(decoded(saved["dt_word"]) == DT, "saved SSPRK3 timestep")
        old = list(map(decoded, old_words))
        y1, y2, z, y3, out = [list(map(decoded, row)) for row in words]
        amplitude = initial_max + (k - 1) * growth
        caps = (amplitude + defect, amplitude + 2 * defect, amplitude + 2 * defect + middle,
                amplitude + 3 * defect + middle, amplitude + growth)
        require(all(max(map(abs, stage)) <= bound for stage, bound in zip((y1, y2, z, y3, out), caps, strict=True)),
                "FP3 stage envelope")
        local = ((y1, exact_fe(DX, DT, old), defect), (y2, exact_fe(DX, DT, y1), defect),
                 (z, mix(a, old, b, y2), middle), (y3, exact_fe(DX, DT, z), defect),
                 (out, mix(c, old, e, y3), final))
        require(all(max(abs(x - y) for x, y in zip(actual, ideal, strict=True)) <= bound
                    for actual, ideal, bound in local), "FP3 individual stage defects")
        require(l1(out, exact_step("ssprk3", DX, DT, old)) <= len(old) * budget, "FP3 local weighted bound")
        exact = exact_step("ssprk3", DX, DT, exact)
        error = DX * l1(out, exact)
        exact_errors.append(hexadecimal_fraction(error))
        require(dyadic["prefixes"][k]["prefix"] == shadow["prefixes"][k]["prefix"] == k, "reported prefix")
        require(error <= k * len(old) * DX * budget
                and error <= Q(dyadic["prefixes"][k]["weighted_l1_upper_bound"])
                and error <= Q(shadow["prefixes"][k]["weighted_l1_upper_bound"]), "SSPRK3 common weighted prefix")
        if issued:
            require(error <= apriori_bounds[k], f"FP3 a priori bound missed exact error at prefix {k}")
        old_words = saved["output_words"]
    return {"fp3_common_ssprk3_prefixes": STEPS + 1, "negative_controls": True,
            "exact_weighted_l1_by_prefix": exact_errors}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("revision")
    options = parser.parse_args()
    print(json.dumps(check(options.executable.resolve(), options.revision), sort_keys=True))
