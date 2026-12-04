"""Measure error-only first-order Euler horizons on E1W replay fixtures."""

import argparse
import sys
from fractions import Fraction as Q
from math import ceil, floor, isfinite, isqrt
from time import perf_counter

import e1w_study_oracle as e1w
from e1w_study_oracle import Rejected, e1e, words


BITS = 192
GRID = 1 << BITS
GRID_UNIT = Q(1, GRID)


class Interval:
    """Closed interval with endpoints stored in units of 2^-BITS."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    @classmethod
    def point(cls, x):
        scaled = Q(x) * GRID
        return cls(floor(scaled), ceil(scaled))

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __mul__(self, other):
        a, b = self.lo, self.hi
        c, d = other.lo, other.hi
        products = (a * c, a * d, b * c, b * d)
        return Interval(min(products) >> BITS, -(-max(products) >> BITS))

    def __truediv__(self, other):
        if other.lo <= 0 <= other.hi:
            raise Rejected("undefined-division")
        a, b = self.lo << BITS, self.hi << BITS
        c, d = other.lo, other.hi
        return Interval(min(a // c, a // d, b // c, b // d),
                        -min(-a // c, -a // d, -b // c, -b // d))

    def __abs__(self):
        lo = 0 if self.lo <= 0 <= self.hi else min(abs(self.lo), abs(self.hi))
        return Interval(lo, self.mag())

    def mag(self):
        return max(abs(self.lo), abs(self.hi))

    def sqrt(self):
        if self.lo < 0:
            raise Rejected("invalid-parameters")
        upper = self.hi << BITS
        return Interval(isqrt(self.lo << BITS), 1 + isqrt(upper - 1) if upper else 0)

    def max_hull(self, other):
        return Interval(max(self.lo, other.lo), max(self.hi, other.hi))

    def with_zero(self):
        return Interval(min(0, self.lo), max(0, self.hi))


point = Interval.point
ZERO, ONE, HALF, TWO = map(point, (0, 1, Q(1, 2), 2))


def audit(x):
    if x.lo < GRID >> 24:
        raise Rejected("invalid-parameters")


def matvec(matrix, vector):
    return tuple(sum((x * y for x, y in zip(row, vector, strict=True)), ZERO)
                 for row in matrix)


def norm(matrix):
    return max(sum(v.mag() for v in vector) for vector in matrix)


def characteristic(state, gm1, gamma):
    rho, m, energy = state
    audit(rho)
    u = m / rho
    p = gm1 * (energy - m * m / (TWO * rho))
    audit(p)
    c = (gamma * p / rho).sqrt()
    # Freeze rational u and c. The analytic inverse belongs to these same values.
    u, c = Interval(u.lo, u.lo), Interval(c.lo, c.lo)
    kinetic = HALF * u * u
    h = kinetic + c * c / gm1
    columns = ((ONE, u - c, h - u * c), (ONE, u, kinetic), (ONE, u + c, h + u * c))
    pressure = tuple(gm1 * z / (c * c) for z in (kinetic, -u, ONE))
    momentum = (-u / c, ONE / c, ZERO)
    inverse = (tuple(HALF * (p - m) for p, m in zip(pressure, momentum, strict=True)),
               (ONE - pressure[0], -pressure[1], -pressure[2]),
               tuple(HALF * (p + m) for p, m in zip(pressure, momentum, strict=True)))
    return columns, inverse


def derivatives(state, columns, gm1, gamma):
    rho, m, energy = state
    audit(rho)
    u = m / rho
    p = gm1 * (energy - m * m / (TWO * rho))
    audit(p)
    c2 = gamma * p / rho
    c = c2.sqrt()
    sign = Interval(GRID if u.lo > 0 else -GRID, -GRID if u.hi < 0 else GRID)
    d_speed, d_flux = [], []
    for dr, dm, de in columns:
        du = (dm - u * dr) / rho
        dp = gm1 * (de - u * dm + HALF * u * u * dr)
        d_speed.append(sign * du + (gamma * dp - c2 * dr) / (TWO * c * rho))
        d_flux.append((dm, m * du + u * dm + dp,
                       (energy + p) * du + u * (de + dp)))
    return abs(u) + c, d_speed, d_flux


def stage_factor(box, bases, ratio, gm1, gamma):
    n = len(box)
    assert n >= 3
    half_ratio = HALF * ratio
    cells = [derivatives(u, t, gm1, gamma) for u, (t, _) in zip(box, bases, strict=True)]
    faces = []
    for i, (al, dl, fl) in enumerate(cells):
        j = (i + 1) % n
        ar, dr, fr = cells[j]
        if al.lo > ar.hi:
            dr = (ZERO,) * 3
        elif ar.lo > al.hi:
            dl = (ZERO,) * 3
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

    largest = GRID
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
            columns.append(tuple(v + (ONE if k == s else ZERO) for s, v in enumerate(center)))
            right_column = tuple(-a - half_ratio * f
                                 for a, f in zip(right[k], cells[j][2][k], strict=True))
            columns.append(matvec(inverse, right_column))
        largest = max(largest, norm(zip(*columns)))
    return largest


def characteristic_restart(method, dx, dt, gamma):
    gamma, dx, dt = map(point, (gamma, dx, dt))
    gm1, ratio = gamma - ONE, dt / dx
    radius = 0
    previous = None

    def advance(old, output):
        nonlocal radius, previous
        initial = [tuple(map(point, u)) for u in old]
        bases = [characteristic(u, gm1, gamma) for u in initial]
        row_norms = [tuple(sum(v.mag() for v in row) for row in zip(*columns))
                     for columns, _ in bases]
        to_conserved = max(max(row) for row in row_norms)
        change = GRID
        if previous is not None:
            change = max(GRID, *(norm(zip(*(matvec(inv, col) for col in prev)))
                                 for prev, (_, inv) in zip(previous, bases, strict=True)))
        start_radius = ceil_div(change * radius, GRID)

        def stage(center, spread):
            tube = []
            for u, row in zip(center, row_norms, strict=True):
                widths = (ceil_div(v * spread, GRID) for v in row)
                tube.append(tuple(Interval(x.lo - w, x.hi + w)
                                  for x, w in zip(u, widths, strict=True)))
            lip = stage_factor(tube, bases, ratio, gm1, gamma)
            value = e1e.euler(dx, dt, center, gamma, point, Interval.sqrt, audit, Interval.max_hull)
            return value, lip

        local, l1 = stage(initial, start_radius)
        factor = l1 * GRID_UNIT
        if method == "ssprk3":
            second, l2 = stage(local, ceil_div(l1 * start_radius, GRID))
            third = e1e.blend(point(Q(3, 4)), initial, point(Q(1, 4)), second)
            third_factor = Q(3, 4) + Q(1, 4) * l2 * l1 * GRID_UNIT**2
            last, l3 = stage(third, ceil(third_factor * start_radius))
            local = e1e.blend(point(Q(1, 3)), initial, point(Q(2, 3)), last)
            factor = Q(1, 3) + Q(2, 3) * l3 * GRID_UNIT * third_factor
        defect = max(v.mag() for u, w, (_, inv) in zip(local, output, bases, strict=True)
                     for v in matvec(inv, tuple(x - point(y) for x, y in zip(u, w, strict=True))))
        # The rounded start_radius was used only for the stage domains.
        factor *= change * GRID_UNIT
        radius = ceil(factor * radius) + defect
        previous = [columns for columns, _ in bases]
        error = to_conserved * radius * GRID_UNIT**2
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


def shadow_step(method, dx, dt, old, gamma):
    initial = [tuple(map(point, u)) for u in old]
    box = e1e.advance(method, dx, dt, initial, gamma, point,
                      Interval.sqrt, audit, Interval.max_hull)
    return [tuple(Q((x.lo + x.hi) // 2, GRID) for x in cell) for cell in box]


def shadow_run(method, dx, dt, gamma, initial, count):
    """Enclose the exact trajectory around a separately generated reference replay."""
    check_step = characteristic_restart(method, dx, dt, gamma)
    grid_dx, grid_dt, grid_gamma = map(point, (dx, dt, gamma))
    machine = shadow = initial
    generation = checker = 0.0
    peak_shadow, peak_distance, peak_error = Q(0), Q(0), Q(0)
    for k in range(1, count + 1):
        start = perf_counter()
        try:
            next_machine = e1e.machine_step(method, dx, dt, machine, gamma)
            next_shadow = shadow_step(method, grid_dx, grid_dt, shadow, grid_gamma)
        except Rejected as exc:
            generation += perf_counter() - start
            reason = f"generation-{exc}"
            break
        generation += perf_counter() - start

        start = perf_counter()
        try:
            check_words(method, dx, dt, machine, next_machine, gamma)
            error, _, _ = check_step(shadow, next_shadow)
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

        peak_shadow = max(peak_shadow, error)
        peak_distance = max(peak_distance, distance)
        peak_error = max(peak_error, bound)
        machine, shadow = next_machine, next_shadow
    else:
        return count, "step-limit", peak_shadow, peak_distance, peak_error, checker, generation
    return k - 1, reason, peak_shadow, peak_distance, peak_error, checker, generation


def self_check():
    a, b = point(Q(-7, 3)), point(Q(-2, 5))
    for interval, exact in ((a * b, Q(14, 15)), (a / b, Q(35, 6)),
                            (point(4).sqrt(), Q(2))):
        assert interval.lo <= exact * GRID <= interval.hi
    assert point(2).sqrt().lo**2 <= 2 * GRID**2 <= point(2).sqrt().hi**2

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

        accepted, reason, _, _, bound, _, _ = shadow_run(
            method, dx, dt, gamma, initial_wave, 3)
        assert (accepted, reason) == (3, "step-limit")
        lower = max(max(0, x.lo - Q(w), Q(w) - x.hi) for x, w in zip(
            e1e.flatten(direct), e1e.flatten(old), strict=True))
        assert lower <= bound < Q(1, 2**48)
    print("Rational arithmetic, tied speed and independent short replay checks passed.")


def main():
    if sys.argv[1:] == ["check"]:
        self_check()
        return
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=("reference-wave", "shock"))
    parser.add_argument("n", type=int, choices=(16, 64))
    parser.add_argument("cfl", type=float, choices=(0.1, 0.5))
    parser.add_argument("method", choices=e1e.METHODS)
    parser.add_argument("technique", choices=("naive", "a", "c", "characteristic", "shadow"))
    parser.add_argument("--steps", type=int, default=1000)
    args = parser.parse_args()
    if args.steps < 1:
        parser.error("--steps must be positive")
    fixture = e1w.reference_wave if args.case == "reference-wave" else (
        lambda n, cfl: e1e.fixture("shock", n, cfl))
    initial, dx, dt, gamma = fixture(args.n, args.cfl)
    if args.technique == "shadow":
        accepted, reason, shadow, distance, bound, checker, generation = shadow_run(
            args.method, dx, dt, gamma, initial, args.steps)
        print(f"| {args.case} | {args.n} | {args.cfl:g} | {args.method} | {accepted} | {reason} "
              f"| {float(shadow):.7g} | {float(distance):.7g} | {float(bound):.7g} "
              f"| {checker:.3f} | {generation:.3f} |")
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
