"""Proposal controls for E1I-B. Uses Fraction and the existing independent E1P/E1S replays."""

from fractions import Fraction as Q
from math import ceil, floor, isfinite
from time import perf_counter

from e1p_propagation_oracle import step
from e1s_ssprk3_oracle import mix, mix_error, ssprk_stages, weighted_distance, words


class Rejected(ValueError):
    pass


class Dyadic:
    def __init__(self, lo, hi, scale):
        self.lo, self.hi, self.scale = lo, hi, scale

    def round(self, lo, hi):
        lo, hi = Q(floor(lo * self.scale), self.scale), Q(ceil(hi * self.scale), self.scale)
        if max(abs(lo), abs(hi)) > 2**1024:
            raise Rejected("endpoint-limit")
        return Dyadic(lo, hi, self.scale)

    def __add__(self, other):
        return self.round(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return self.round(self.lo - other.hi, self.hi - other.lo)

    def __neg__(self):
        return self.round(-self.hi, -self.lo)

    def __mul__(self, other):
        values = [x * y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return self.round(min(values), max(values))

    def __truediv__(self, other):
        if other.lo <= 0 <= other.hi:
            raise Rejected("undefined-division")
        values = [x / y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return self.round(min(values), max(values))

    def __abs__(self):
        lo = 0 if self.lo <= 0 <= self.hi else min(abs(self.lo), abs(self.hi))
        return self.round(lo, max(abs(self.lo), abs(self.hi)))

    def max_hull(self, other):
        return self.round(max(self.lo, other.lo), max(self.hi, other.hi))


EXACT_COEFFS = (Q(3, 4), Q(1, 4), Q(1, 3), Q(2, 3))
FLOAT_COEFFS = tuple(map(float, EXACT_COEFFS))
FE_WORDS = (
    ("3feeaaaaaaaaaaab", "3ffc555555555555", "3fd1555555555555"),
    ("3fedaa38e38e38e4", "3ff9e28e38e38e39", "3fdd215555555555"),
    ("3fecf709ca28086e", "3ff81a7740f14044", "3fe2d407b3f5770c"),
)
SSPRK3_WORDS = (
    ("3feecf235ef11350", "3ffce53ee513889a", "3fcd997b5b9f6de9"),
    ("3fee51e872638f7e", "3ffbadb447a28028", "3fd4a55dfcaee05a"),
)


def hull_step(dx, dt, state, ssprk3):
    two = Dyadic(Q(2), Q(2), dx.scale)

    def face(left, right):
        mean = (left * left / two + right * right / two) / two
        return mean - abs(left).max_hull(abs(right)) / two * (right - left)

    def euler(old):
        faces = [face(a, b) for a, b in zip(old, old[1:] + old[:1], strict=True)]
        return [u + dt * (-(faces[i] - faces[i - 1]) / dx) for i, u in enumerate(old)]

    if not ssprk3:
        return euler(state)
    a, b, c, d = (dx.round(x, x) for x in EXACT_COEFFS)
    return mix(c, state, d, euler(mix(a, state, b, euler(euler(state)))))


def native_trace(dx, timesteps, initial, ssprk3):
    state = list(map(float, initial))
    for dt in timesteps:
        if ssprk3:
            stages = ssprk_stages(float(dx), float(dt), state, FLOAT_COEFFS)
        else:
            stages = (step(float(dx), float(dt), state),)
        yield stages
        state = stages[-1]


def enclosure(dx, timesteps, initial, outputs, ssprk3, p, width_limit, error_limit):
    if not 16 <= p <= 256:
        raise Rejected("precision")
    if not (1 <= len(initial) <= 4096 and 1 <= len(timesteps) <= 256
            and len(timesteps) * len(initial) <= 262144
            and len(outputs) == len(timesteps) and all(len(u) == len(initial) for u in outputs)):
        raise Rejected("shape-or-resource-limit")
    if not all(isfinite(x) for x in (dx, *timesteps, *initial)):
        raise Rejected("nonfinite")
    if dx <= 0 or any(dt < 0 for dt in timesteps) or min(width_limit, error_limit) < 0:
        raise Rejected("parameters")
    if any(max(b.numerator.bit_length(), b.denominator.bit_length()) > 2048
           for b in (width_limit, error_limit)):
        raise Rejected("budget-size")
    scale = 2**p

    def singleton(x):
        return Dyadic(Q(x), Q(x), scale)

    state = list(map(singleton, initial))
    reports = []
    for k, (dt, output, stages) in enumerate(zip(
            timesteps, outputs, native_trace(dx, timesteps, initial, ssprk3), strict=True), 1):
        if not all(map(isfinite, output)):
            raise Rejected("nonfinite", k)
        if words(output) != words(stages[-1]):
            raise Rejected("word-binding", k)
        try:
            state = hull_step(singleton(dx), singleton(dt), state, ssprk3)
        except Rejected as failure:
            raise Rejected(failure.args[0], k) from failure
        width = max(x.hi - x.lo for x in state)
        bound = max(max(abs(Q(w) - x.lo), abs(Q(w) - x.hi)) for x, w in zip(state, output, strict=True))
        if width > width_limit:
            raise Rejected("width-budget", k)
        if bound > error_limit:
            raise Rejected("error-budget", k)
        reports.append((state, width, bound))
    return reports


def short_control(ssprk3):
    # The same inputs and budgets as the accepted E1P and E1S accepting controls.
    dx, radius, initial = 3.0, Q(2), [1.0, 2.0, 0.0]
    dt = [0.25, 0.125] if ssprk3 else [0.25] * 3
    traces = list(native_trace(dx, dt, initial, ssprk3))
    outputs = [stages[-1] for stages in traces]
    assert tuple(map(words, outputs)) == (SSPRK3_WORDS if ssprk3 else FE_WORDS)
    exact = list(map(Q, initial))
    old = initial
    budget = Q(1, 2**52)
    per_step = Q(2, 3) * (2 * budget / 4 + 2 * budget) + budget + radius / 2**54 if ssprk3 else budget
    prefixes = enclosure(dx, dt, initial, outputs, ssprk3, 80, Q(1, 2**60), Q(1, 2**50))
    for k, ((box, width, bound), t, stages) in enumerate(zip(prefixes, dt, traces, strict=True), 1):
        assert 4 * radius * Q(t) <= Q(dx)
        if ssprk3:
            first, second, blend, third, out = stages
            a, b, c, d = FLOAT_COEFFS
            local = [
                (step(Q(dx), Q(t), list(map(Q, before))), after)
                for before, after in ((old, first), (first, second), (blend, third))
            ]
            assert mix_error(a, old, b, second, blend) <= budget
            assert mix_error(c, old, d, third, out) <= budget
            exact = ssprk_stages(Q(dx), Q(t), exact, EXACT_COEFFS)[-1]
        else:
            local = [(step(Q(dx), Q(t), list(map(Q, old))), stages[-1])]
            exact = step(Q(dx), Q(t), exact)
        for expected, observed in local:
            assert max(abs(Q(w) - q) for q, w in zip(expected, observed, strict=True)) <= budget
        out = stages[-1]
        assert all(abs(q) <= radius for state in [old, exact, *stages] for q in state)
        assert all(x.lo <= q <= x.hi for x, q in zip(box, exact, strict=True))
        assert max(abs(Q(w) - q) for w, q in zip(out, exact, strict=True)) <= bound
        l1 = Q(dx) * len(initial) * k * per_step
        assert weighted_distance(Q(dx), out, exact) <= l1
        interval_l1 = Q(dx) * sum(max(abs(Q(w) - x.lo), abs(Q(w) - x.hi))
                                  for w, x in zip(out, box, strict=True))
        assert weighted_distance(Q(dx), out, exact) <= interval_l1
        comparison = "E1S" if ssprk3 else "E1P"
        print(f"{'SSPRK3' if ssprk3 else 'FE'} prefix={k} words={words(out)} width={width} "
              f"interval_cell={bound} interval_L1={interval_l1} "
              f"{comparison}_L1={l1} {comparison}_cell={l1 / Q(dx)}")
        old = out


def expect_rejection(reason, prefix, *args):
    try:
        enclosure(*args)
    except Rejected as failure:
        assert failure.args == (reason, prefix), failure.args
        return
    raise AssertionError(f"expected {reason} at prefix {prefix}")


def check():
    short_control(False)
    short_control(True)
    initial = [2.0**-81, 0.0]
    outputs = [step(1.0, 0.125, initial)]
    near_sonic = enclosure(1.0, [0.125], initial, outputs, False, 80, Q(1, 2**60), Q(1, 2**50))
    assert len(near_sonic) == 1
    for ssprk3 in (False, True):
        initial, dt = [0.3] * 5 + [0.7], [0.25] * 3
        outputs = [stages[-1] for stages in native_trace(3.0, dt, initial, ssprk3)]
        reports = enclosure(3.0, dt, initial, outputs, ssprk3, 80, Q(1, 2**60), Q(1, 2**50))
        assert len(reports) == 3 and reports[0][1] > 0
        if not ssprk3:
            left, right = reports[0][0][2:4]
            assert left.lo == right.lo < left.hi == right.hi
        print(f"{'SSPRK3' if ssprk3 else 'FE'} plateau accepted at p=80 for 3 steps; "
              f"max_width={max(width for _, width, _ in reports)}")
    singleton = [-0.0]
    zero = step(1.0, 0.0, singleton)
    assert words(zero) == ("8000000000000000",)
    assert len(enclosure(1.0, [0.0], singleton, [zero], False, 80, Q(0), Q(0))) == 1
    expect_rejection("word-binding", 1, 1.0, [0.0], singleton, [[0.0]], False, 80, Q(0), Q(0))

    initial, dt = [0.5, 0.75, 0.625], [0.125] * 3
    outputs = [stages[-1] for stages in native_trace(3.0, dt, initial, False)]
    reports = enclosure(3.0, dt, initial, outputs, False, 64, Q(1), Q(1))
    widths = [width for _, width, _ in reports]
    assert widths[0] == Q(1, 2**64) and widths[1] > widths[0]
    expect_rejection("width-budget", 2, 3.0, dt, initial, outputs, False, 64, widths[0], Q(1))
    expect_rejection("error-budget", 1, 3.0, dt, initial, outputs, False, 64, Q(1), Q(0))
    tampered = [[-outputs[0][0], *outputs[0][1:]], *outputs[1:]]
    expect_rejection("word-binding", 1, 3.0, dt, initial, tampered, False, 64, Q(1), Q(1))
    nonfinite = [[float("inf"), *outputs[0][1:]], *outputs[1:]]
    expect_rejection("nonfinite", 1, 3.0, dt, initial, nonfinite, False, 64, Q(1), Q(1))
    print(f"FE width growth at p=64: {widths}; prefix 2 exceeds the prefix-1 limit")


def measure():
    for n, count in ((64, 8), (512, 16), (4096, 8)):
        initial = [0.5 + (17 * i % 127) / 256 for i in range(n)]
        dx, dt = 1.0 / n, [0.125 / n] * count
        for ssprk3 in (False, True):
            outputs = [stages[-1] for stages in native_trace(dx, dt, initial, ssprk3)]
            for p in (64, 80):
                start = perf_counter()
                reports = [(width, bound) for _, width, bound in
                           enclosure(dx, dt, initial, outputs, ssprk3, p, Q(1, 2**40), Q(1, 2**40))]
                elapsed = perf_counter() - start
                widths, bounds = zip(*reports, strict=True)
                print(f"{'SSPRK3' if ssprk3 else 'FE'} N={n} steps={count} p={p} "
                      f"first_width={float(widths[0]):.6g} max_width={float(max(widths)):.6g} "
                      f"max_bound={float(max(bounds)):.6g} oracle_seconds={elapsed:.3f}")


if __name__ == "__main__":
    import sys

    check()
    if "--measure" in sys.argv:
        measure()
