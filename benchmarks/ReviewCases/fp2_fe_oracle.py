"""Exact fraction check of the binary64 FE majorant used by the common C2 fixture."""

from fractions import Fraction as Q
import math
import struct

UNIT = Q(1, 2**53)
HALF_SUBNORMAL = Q(1, 2**1075)
MAX_FINITE = (2**53 - 1) * 2**971


def forward_majorant(amplitude, width, time_cap):
    def rounded(ideal, perturbation, allowance, *operands):
        pre_rounding = ideal + perturbation
        return ideal, perturbation + UNIT * pre_rounding + allowance, max(
            (pre_rounding, *(op[2] for op in operands))
        )

    def add(a, b):
        return rounded(a[0] + b[0], a[1] + b[1], 0, a, b)

    def multiply(a, b):
        perturbation = a[0] * b[1] + b[0] * a[1] + a[1] * b[1]
        return rounded(a[0] * b[0], perturbation, HALF_SUBNORMAL, a, b)

    def divide(a, divisor):
        return rounded(a[0] / divisor, a[1] / divisor, HALF_SUBNORMAL, a)

    state = (amplitude, Q(0), amplitude)
    time = (time_cap, Q(0), time_cap)
    flux = divide(multiply(state, state), 2)
    jump = add(state, state)
    viscosity = multiply(divide(state, 2), jump)
    face = add(divide(add(flux, flux), 2), viscosity)
    return add(state, multiply(time, divide(add(face, face), width)))


def check_fixture(lean_defect, lean_peak, lean_tiny_peak, width, time_cap, initial_words, schedule):
    envelope, cells, limit = Q(17, 16), 4, 4
    if len(initial_words) != cells or len(schedule) != limit:
        raise ValueError("the common FP2 fixture requires four cells and four saved steps")
    initial = max(map(abs, initial_words))
    if initial > 1 or any(not 0 <= t <= time_cap for t in schedule):
        raise ValueError("the saved initial state or timestep exceeds the FP2 envelope")
    _, defect, peak = forward_majorant(envelope, width, time_cap)
    if (defect, peak) != (lean_defect, lean_peak):
        raise ValueError("the independent majorants differ from Lean")
    if not (peak <= MAX_FINITE and 4 * envelope * time_cap <= width and initial + limit * defect <= envelope):
        raise ValueError("common fixture fails a required FP2 premise")
    if not Q(27, 2**61) <= limit * cells * width * defect < Q(1, 2**46):
        raise ValueError("common fixture bound lies outside its acceptance range")

    endpoint = 4 * time_cap
    _, endpoint_defect, _ = forward_majorant(Q(1), endpoint, time_cap)
    if not (endpoint_defect > 0 and 4 * envelope * time_cap > endpoint):
        raise ValueError("CFL endpoint must reject an unchanged or enlarged envelope")
    tiny_width, tiny_dt = Q(16, 2**1074), Q(1, 2**1074)
    if not (4 * tiny_dt <= tiny_width and forward_majorant(Q(1), tiny_width, tiny_dt)[2] == lean_tiny_peak
            and lean_tiny_peak > MAX_FINITE):
        raise ValueError("the quotient overflow guard missed the small-width case")
    if float(HALF_SUBNORMAL) != 0.0 or float(3 * HALF_SUBNORMAL) != float(4 * HALF_SUBNORMAL):
        raise ValueError("binary64 subnormal halfway control failed")
    signed_zero = struct.unpack(">d", bytes.fromhex("8000000000000000"))[0]
    if Q(signed_zero) != 0 or math.copysign(1, signed_zero) != -1:
        raise ValueError("negative zero control failed")

    bounds = [k * cells * width * defect for k in range(len(schedule) + 1)]
    below = (bounds[-2] + bounds[-1]) / 2
    rejection = next((k for k, bound in enumerate(bounds) if bound > below), None)
    if rejection != len(schedule) or bounds[0] != 0:
        raise ValueError("the budget control must accept prefix zero and first exceed at prefix four")
    return bounds
