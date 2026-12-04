"""Measure error-only first-order Euler horizons on E1W replay fixtures."""

import argparse
import sys
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from math import ceil, floor, isfinite, isqrt, log2, pi, sin
from time import perf_counter

import e1w_study_oracle as e1w
from e1w_study_oracle import Rejected, e1e, words


BITS = 192


class Interval:
    """Closed interval with endpoints stored in units of the subclass grid."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    @classmethod
    def point(cls, x):
        scaled = Q(x) * cls.grid
        return cls(floor(scaled), ceil(scaled))

    def __add__(self, other):
        return type(self)(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return type(self)(self.lo - other.hi, self.hi - other.lo)

    def __neg__(self):
        return type(self)(-self.hi, -self.lo)

    def __mul__(self, other):
        a, b = self.lo, self.hi
        c, d = other.lo, other.hi
        products = (a * c, a * d, b * c, b * d)
        return type(self)(min(products) >> self.bits, -(-max(products) >> self.bits))

    def __truediv__(self, other):
        if other.lo <= 0 <= other.hi:
            raise Rejected("undefined-division")
        a, b = self.lo << self.bits, self.hi << self.bits
        c, d = other.lo, other.hi
        return type(self)(min(a // c, a // d, b // c, b // d),
                        -min(-a // c, -a // d, -b // c, -b // d))

    def __abs__(self):
        lo = 0 if self.lo <= 0 <= self.hi else min(abs(self.lo), abs(self.hi))
        return type(self)(lo, self.mag())

    def mag(self):
        return max(abs(self.lo), abs(self.hi))

    def sqrt(self):
        if self.lo < 0:
            raise Rejected("invalid-parameters")
        upper = self.hi << self.bits
        return type(self)(isqrt(self.lo << self.bits), 1 + isqrt(upper - 1) if upper else 0)

    def max_hull(self, other):
        return type(self)(max(self.lo, other.lo), max(self.hi, other.hi))

    def with_zero(self):
        return type(self)(min(0, self.lo), max(0, self.hi))


@cache
def interval_grid(bits):
    class GridInterval(Interval):
        __slots__ = ()
        grid = 1 << bits

    GridInterval.bits = bits
    GridInterval.zero, GridInterval.one, GridInterval.half, GridInterval.two = map(
        GridInterval.point, (0, 1, Q(1, 2), 2))
    return GridInterval


def audit(x):
    if x.lo < x.grid >> 24:
        raise Rejected("invalid-parameters")


def matvec(matrix, vector):
    x, y, z = vector
    return tuple(a * x + b * y + c * z for a, b, c in matrix)


def regrid(x, grid):
    shift = x.bits - grid.bits
    if shift == 0:
        return x
    if shift < 0:
        return grid(x.lo << -shift, x.hi << -shift)
    return grid(x.lo >> shift, -(-x.hi >> shift))


def norm(matrix):
    return max(sum(v.mag() for v in vector) for vector in matrix)


def characteristic(state, gm1, gamma):
    grid = type(gamma)
    zero, one, half, two = grid.zero, grid.one, grid.half, grid.two
    rho, m, energy = state
    audit(rho)
    u = m / rho
    p = gm1 * (energy - m * m / (two * rho))
    audit(p)
    c = (gamma * p / rho).sqrt()
    # Freeze rational u and c. The analytic inverse belongs to these same values.
    u, c = grid(u.lo, u.lo), grid(c.lo, c.lo)
    kinetic = half * u * u
    h = kinetic + c * c / gm1
    columns = ((one, u - c, h - u * c), (one, u, kinetic), (one, u + c, h + u * c))
    pressure = tuple(gm1 * z / (c * c) for z in (kinetic, -u, one))
    momentum = (-u / c, one / c, zero)
    inverse = (tuple(half * (p - m) for p, m in zip(pressure, momentum, strict=True)),
               (one - pressure[0], -pressure[1], -pressure[2]),
               tuple(half * (p + m) for p, m in zip(pressure, momentum, strict=True)))
    return columns, inverse


def derivatives(state, columns, gm1, gamma):
    grid = type(gamma)
    zero, one, half, two = grid.zero, grid.one, grid.half, grid.two
    rho, m, energy = state
    audit(rho)
    u = m / rho
    p = gm1 * (energy - m * m / (two * rho))
    audit(p)
    c2 = gamma * p / rho
    c = c2.sqrt()
    sign = grid(grid.grid if u.lo > 0 else -grid.grid, -grid.grid if u.hi < 0 else grid.grid)
    d_speed, d_flux = [], []
    for dr, dm, de in columns:
        du = (dm - u * dr) / rho
        dp = gm1 * (de - u * dm + half * u * u * dr)
        d_speed.append(sign * du + (gamma * dp - c2 * dr) / (two * c * rho))
        d_flux.append((dm, m * du + u * dm + dp,
                       (energy + p) * du + u * (de + dp)))
    return abs(u) + c, d_speed, d_flux


def stage_factor(box, bases, ratio, gm1, gamma):
    grid = type(gamma)
    zero, one, half = grid.zero, grid.one, grid.half
    n = len(box)
    assert n >= 3
    half_ratio = half * ratio
    cells = [derivatives(u, t, gm1, gamma) for u, (t, _) in zip(box, bases, strict=True)]
    faces = []
    for i, (al, dl, fl) in enumerate(cells):
        j = (i + 1) % n
        ar, dr, fr = cells[j]
        if al.lo > ar.hi:
            dr = (zero,) * 3
        elif ar.lo > al.hi:
            dl = (zero,) * 3
        else:
            dl = tuple(v.with_zero() for v in dl)
            dr = tuple(v.with_zero() for v in dr)
        alpha = half_ratio * al.max_hull(ar)
        jump = tuple(half_ratio * (r - l) for l, r in zip(box[i], box[j], strict=True))
        # Store only numerical dissipation derivatives. The physical center terms cancel.
        left = [tuple(alpha * t - v * da for t, v in zip(column, jump, strict=True))
                for column, da in zip(bases[i][0], dl, strict=True)]
        right = [tuple(-alpha * t - v * da for t, v in zip(column, jump, strict=True))
                 for column, da in zip(bases[j][0], dr, strict=True)]
        faces.append((left, right))

    largest = grid.grid
    for i, (_, inverse) in enumerate(bases):
        j = (i + 1) % n
        left, incoming = faces[i - 1]
        outgoing, right = faces[i]
        columns = []
        for k in range(3):
            left_column = tuple(a + half_ratio * f
                                for a, f in zip(left[k], cells[i - 1][2][k], strict=True))
            columns.append(matvec(inverse, left_column))
            center = matvec(inverse, tuple(a - b for a, b in zip(incoming[k], outgoing[k], strict=True)))
            columns.append(tuple(v + (one if k == s else zero) for s, v in enumerate(center)))
            right_column = tuple(-a - half_ratio * f
                                 for a, f in zip(right[k], cells[j][2][k], strict=True))
            columns.append(matvec(inverse, right_column))
        largest = max(largest, norm(zip(*columns)))
    return largest


def characteristic_restart(method, dx, dt, gamma):
    radius = Q(0)
    previous = None

    def advance(old, output, bits=BITS):
        nonlocal radius, previous
        grid = interval_grid(bits)
        scale = grid.grid
        point = grid.point
        gg, gx, gt = map(point, (gamma, dx, dt))
        gm1, ratio = gg - grid.one, gt / gx
        initial = [tuple(map(point, u)) for u in old]
        bases = [characteristic(u, gm1, gg) for u in initial]
        row_norms = [tuple(sum(v.mag() for v in row) for row in zip(*columns))
                     for columns, _ in bases]
        to_conserved = max(max(row) for row in row_norms)
        change = scale
        if previous is not None:
            if previous[0][0][0].bits != bits:
                previous = [tuple(tuple(regrid(x, grid) for x in col) for col in cell)
                            for cell in previous]
            change = max(scale, *(norm(zip(*(matvec(inv, col) for col in prev)))
                                 for prev, (_, inv) in zip(previous, bases, strict=True)))
        start_radius = ceil(change * radius)

        def stage(center, spread):
            tube = []
            for u, row in zip(center, row_norms, strict=True):
                widths = (ceil_div(v * spread, scale) for v in row)
                tube.append(tuple(grid(x.lo - w, x.hi + w)
                                  for x, w in zip(u, widths, strict=True)))
            lip = stage_factor(tube, bases, ratio, gm1, gg)
            value = e1e.euler(gx, gt, center, gg, point, Interval.sqrt, audit, Interval.max_hull)
            return value, lip

        local, l1 = stage(initial, start_radius)
        factor = Q(l1, scale)
        if method == "ssprk3":
            second, l2 = stage(local, ceil_div(l1 * start_radius, scale))
            third = e1e.blend(point(Q(3, 4)), initial, point(Q(1, 4)), second)
            third_factor = Q(3, 4) + Q(l2 * l1, 4 * scale**2)
            last, l3 = stage(third, ceil(third_factor * start_radius))
            local = e1e.blend(point(Q(1, 3)), initial, point(Q(2, 3)), last)
            factor = Q(1, 3) + Q(2, 3) * Q(l3, scale) * third_factor
        defect = max(v.mag() for u, w, (_, inv) in zip(local, output, bases, strict=True)
                     for v in matvec(inv, tuple(x - point(y) for x, y in zip(u, w, strict=True))))
        # The rounded start_radius was used only for the stage domains.
        factor *= Q(change, scale)
        radius = Q(ceil(factor * radius * scale) + defect, scale)
        previous = [columns for columns, _ in bases]
        error = Q(to_conserved, scale) * radius
        return error, 2 * error, factor

    return advance


def ceil_div(a, b):
    return -(-a // b)


def baseline(technique, method, dx, dt, gamma, initial):
    box = [tuple(map(e1e.singleton, u)) for u in initial]
    radius = Q(0)

    def advance(old, output):
        nonlocal box, radius
        if technique == "c":
            point = [tuple(map(e1e.singleton, u)) for u in old]
            around = [tuple(x.round(x.lo - radius, x.hi + radius) for x in u)
                      for u in point]
            _, factor = e1w.centered_step(method, dx, dt, around, gamma, lipschitz=True)
            local = e1e.interval_step(method, dx, dt, point, gamma)
            defect = e1w.max_discrepancy(e1e.flatten(local), e1e.flatten(output))
            radius = Q(ceil((factor * radius + defect) * e1e.GRID), e1e.GRID)
            return radius, 2 * radius, factor
        if technique == "a":
            box, _ = e1w.centered_step(method, dx, dt, box, gamma)
        else:
            box = e1e.interval_step(method, dx, dt, box, gamma)
        components = e1e.flatten(box)
        return e1w.max_discrepancy(components, e1e.flatten(output)), e1w.max_width(components), None

    return advance


def check_words(method, dx, dt, old, output, gamma):
    native = e1e.flatten(output)
    if not all(map(isfinite, native)):
        raise Rejected("nonfinite")
    replay = e1e.machine_step(method, dx, dt, old, gamma)
    if words(native) != words(e1e.flatten(replay)):
        raise Rejected("word-binding")


def run(method, dx, dt, gamma, initial, advance, count):
    old = initial
    elapsed = 0.0
    peak = Q(0)
    widths, factors = [], []
    for k in range(1, count + 1):
        output = e1e.machine_step(method, dx, dt, old, gamma)
        start = perf_counter()
        try:
            check_words(method, dx, dt, old, output, gamma)
            error, width, factor = advance(old, output)
        except Rejected as exc:
            return k - 1, str(exc), elapsed + perf_counter() - start, peak, None, widths, factors
        elapsed += perf_counter() - start
        widths.append(width)
        if factor is not None:
            factors.append(factor)
        if error > e1e.ERROR_BUDGET:
            return k - 1, "error-budget", elapsed, peak, error, widths, factors
        peak = max(peak, error)
        old = output
    return count, "step-limit", elapsed, peak, None, widths, factors


def shadow_step(method, dx, dt, old, gamma, grid):
    point = grid.point
    dx, dt, gamma = map(point, (dx, dt, gamma))
    initial = [tuple(map(point, u)) for u in old]
    box = e1e.advance(method, dx, dt, initial, gamma, point,
                      Interval.sqrt, audit, Interval.max_hull)
    return [tuple(Q((x.lo + x.hi) // 2, grid.grid) for x in cell) for cell in box]


@dataclass
class ShadowResult:
    accepted: int
    reason: str
    shadow: Q
    distance: Q
    bound: Q
    bits_per_step: float
    checker: float
    generation: float
    wall: float


def shadow_run(method, dx, dt, gamma, initial, count, bits=BITS, slope=0, floor_bits=None):
    """Enclose the exact trajectory around a separately generated reference replay."""
    run_start = perf_counter()
    check_step = characteristic_restart(method, dx, dt, gamma)
    machine = shadow = initial
    generation = checker = 0.0
    peak_shadow, peak_distance, peak_error = Q(0), Q(0), Q(0)
    first = Q(0)
    accepted, reason = 0, "step-limit"
    for k in range(1, count + 1):
        precision = bits if floor_bits is None else min(bits, floor_bits + ceil((count - k) * slope))
        start = perf_counter()
        try:
            next_machine = e1e.machine_step(method, dx, dt, machine, gamma)
            next_shadow = shadow_step(method, dx, dt, shadow, gamma, interval_grid(precision))
        except Rejected as exc:
            generation += perf_counter() - start
            reason = f"generation-{exc}"
            break
        generation += perf_counter() - start

        start = perf_counter()
        try:
            check_words(method, dx, dt, machine, next_machine, gamma)
            error, _, _ = check_step(shadow, next_shadow, precision)
            distance = max(abs(Q(a) - b) for a, b in zip(
                e1e.flatten(next_machine), e1e.flatten(next_shadow), strict=True))
            bound = error + distance
            if bound > e1e.ERROR_BUDGET:
                raise Rejected("error-budget")
        except Rejected as exc:
            checker += perf_counter() - start
            reason = str(exc)
            break
        checker += perf_counter() - start

        if k == 1:
            first = error
        accepted = k
        peak_shadow = max(peak_shadow, error)
        peak_distance = max(peak_distance, distance)
        peak_error = max(peak_error, bound)
        machine, shadow = next_machine, next_shadow
    ratio = peak_shadow / first if first else Q(0)
    growth = (log2(ratio.numerator) - log2(ratio.denominator)) / (accepted - 1) if ratio and accepted > 1 else 0
    return ShadowResult(accepted, reason, peak_shadow, peak_distance, peak_error, growth,
                        checker, generation, perf_counter() - run_start)


def self_check():
    grid = interval_grid(BITS)
    point, scale = grid.point, grid.grid
    a, b = point(Q(-7, 3)), point(Q(-2, 5))
    for interval, exact in ((a * b, Q(14, 15)), (a / b, Q(35, 6)),
                            (point(4).sqrt(), Q(2))):
        assert interval.lo <= exact * scale <= interval.hi
    assert point(2).sqrt().lo**2 <= 2 * scale**2 <= point(2).sqrt().hi**2

    initial = [(1., 0., 1.)] * 4
    for method in e1e.METHODS:
        check_step = characteristic_restart(method, 1, Q(1, 8), 2)
        error, _, factor = check_step(initial, initial)
        assert 1 <= factor <= 1 + Q(1, 2**48)
        assert error <= Q(1, 2**48)

        initial_wave, dx, dt, gamma = e1w.reference_wave(8, 0.5)
        check_step = characteristic_restart(method, dx, dt, gamma)
        old = initial_wave
        direct = [tuple(map(e1e.singleton, u)) for u in old]
        for _ in range(3):
            new = e1e.machine_step(method, dx, dt, old, gamma)
            direct = e1e.interval_step(method, dx, dt, direct, gamma)
            error, _, _ = check_step(old, new)
            observed = e1w.max_discrepancy(e1e.flatten(direct), e1e.flatten(new))
            assert observed <= error
            old = new

        shadow_check(method, dx, dt, gamma, initial_wave, direct, old)

    sample = grid(-9, 9)
    coarse = regrid(sample, interval_grid(BITS - 2))
    assert (coarse.lo, coarse.hi) == (-3, 3)
    fine = regrid(coarse, grid)
    assert (fine.lo, fine.hi) == (-12, 12)
    print("Rational arithmetic, tied speed and independent short replay checks passed.")


def shadow_check(method, dx, dt, gamma, initial_wave, direct, machine):
    """Check fixed and changing grids against an independent interval trajectory."""
    result = shadow_run(method, dx, dt, gamma, initial_wave, 3)
    assert (result.accepted, result.reason) == (3, "step-limit")
    lower = max(max(0, x.lo - Q(w), Q(w) - x.hi) for x, w in zip(
        e1e.flatten(direct), e1e.flatten(machine), strict=True))
    assert lower <= result.bound < Q(1, 2**48)
    scheduled = shadow_run(method, dx, dt, gamma, initial_wave, 3, 128, 16, 96)
    assert scheduled.accepted == 3 and lower <= scheduled.bound < Q(1, 2**48)


def perturbed_wave(n, cfl):
    wave, dx, _, gamma = e1w.reference_wave(n, cfl)
    edges = [sin(2 * pi * i * dx) for i in range(n)] + [0.0]
    initial = [e1e.conserved(gamma, rho, 2.0, 1 + 0.02 * (b - a) / (2 * pi * dx))
               for (rho, _, _), a, b in zip(wave, edges[:-1], edges[1:], strict=True)]
    speed = max(e1e.primitives(gamma, u, float, e1e.sqrt_binary64, e1e.no_check)[1]
                for u in initial)
    return initial, dx, cfl * dx / speed, gamma


def shadow_row(label, result):
    print(f"| {label} | {result.accepted} | {result.reason} | {float(result.shadow):.7g} "
          f"| {float(result.distance):.7g} | {float(result.bound):.7g} | {result.bits_per_step:.6f} "
          f"| {result.checker:.3f} | {result.generation:.3f} | {result.wall:.3f} |", flush=True)


def qualify(method, dx, dt, gamma, initial, count, label):
    results = {}

    def fixed(bits):
        if bits not in results:
            results[bits] = shadow_run(method, dx, dt, gamma, initial, count, bits)
            shadow_row(f"{label} | {bits} | fixed", results[bits])
        return results[bits]

    fixed(BITS)
    low = 63
    for high in (64, 96, 128, 192, 256, 384, 512):
        if fixed(high).accepted == count:
            break
        low = high
    else:
        print(f"Precision search {label} found no passing grid through 512 bits.")
        return
    while high - low > 1:
        mid = (low + high) // 2
        if fixed(mid).accepted == count:
            high = mid
        else:
            low = mid

    passing = fixed(high)
    pilot_bits = min((bits for bits, result in results.items()
                      if bits >= BITS and result.accepted == count), default=high)
    growth = fixed(pilot_bits).bits_per_step
    estimate = ceil(count * growth + 38 + 16)
    start_bits = high + 12
    floor_bits = max(64, start_bits - ceil((count - 1) * growth))
    comparison = fixed(start_bits)
    scheduled = shadow_run(method, dx, dt, gamma, initial, count, start_bits, growth, floor_bits)
    shadow_row(f"{label} | {start_bits}–{floor_bits} | schedule", scheduled)
    savings = 100 * (1 - scheduled.wall / comparison.wall)
    print(f"Precision summary | {label} | {low} | {high} | {pilot_bits} | {estimate} "
          f"| {start_bits} | {floor_bits} | {passing.wall:.3f} | {comparison.wall:.3f} "
          f"| {scheduled.wall:.3f} | {savings:.2f}% |", flush=True)


def main():
    if sys.argv[1:] == ["check"]:
        self_check()
        return
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=("reference-wave", "perturbed-wave", "shock"))
    parser.add_argument("n", type=int, choices=(16, 64, 256))
    parser.add_argument("cfl", type=float, choices=(0.1, 0.5))
    parser.add_argument("method", choices=e1e.METHODS)
    parser.add_argument("technique", choices=("naive", "a", "c", "characteristic", "shadow", "qualify"))
    parser.add_argument("--steps", type=int, default=1000)
    parser.add_argument("--bits", type=int, default=BITS)
    args = parser.parse_args()
    if args.steps < 1:
        parser.error("--steps must be positive")
    if not 64 <= args.bits <= 1024:
        parser.error("--bits must be between 64 and 1024")
    if args.case == "shock":
        initial, dx, dt, gamma = e1e.fixture("shock", args.n, args.cfl)
    else:
        fixture = perturbed_wave if args.case == "perturbed-wave" else e1w.reference_wave
        initial, dx, dt, gamma = fixture(args.n, args.cfl)
    label = f"{args.case} | {args.n} | {args.cfl:g} | {args.method} | {args.steps}"
    if args.technique == "shadow":
        result = shadow_run(args.method, dx, dt, gamma, initial, args.steps, args.bits)
        shadow_row(f"{label} | {args.bits} | fixed", result)
        return
    if args.technique == "qualify":
        qualify(args.method, dx, dt, gamma, initial, args.steps, label)
        return
    checker = (characteristic_restart(args.method, dx, dt, gamma)
               if args.technique == "characteristic"
               else baseline(args.technique, args.method, dx, dt, gamma, initial))
    accepted, reason, elapsed, peak, rejected, widths, factors = run(
        args.method, dx, dt, gamma, initial, checker, args.steps)
    ratios = [b / a for a, b in zip(widths, widths[1:]) if a]
    span = factors or ratios
    growth = f"{float(min(span)):.8g}..{float(max(span)):.8g}" if span else "—"
    if ratios and not factors:
        growth += f" ({float(widths[-1] / widths[0])**(1 / (len(widths) - 1)):.8g})"
    rate = f"{float((max(factors) - 1) / Q(dt)):.7g}" if factors else "—"
    first_rate = f"{float((factors[0] - 1) / Q(dt)):.7g}" if factors else "—"
    rejected_bound = f"{float(rejected):.7g}" if rejected is not None else "—"
    print(f"| {args.case} | {args.n} | {args.cfl:g} | {args.method} | {args.technique} "
          f"| {accepted} | {reason} | {float(peak):.7g} | {rejected_bound} | {growth} "
          f"| {rate} | {first_rate} | {elapsed:.3f} |")


if __name__ == "__main__":
    main()
