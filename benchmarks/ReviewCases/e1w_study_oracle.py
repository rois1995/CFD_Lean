"""Measure interval wrapping on the fixed E1E and Burgers control fixtures."""

import argparse
import json
from fractions import Fraction as Q
from math import ceil, isfinite, nextafter, pi, sin
from time import perf_counter

import e1e_euler_oracle as e1e
import e1i_burgers_oracle as burgers
from e1i_burgers_oracle import Dyadic, Rejected
from e1p_propagation_oracle import step as burgers_fe
from e1s_ssprk3_oracle import mix, ssprk_stages, words


STEPS = 1000


def max_discrepancy(box, native):
    return max(max(abs(x.lo - Q(y)), abs(x.hi - Q(y)))
               for x, y in zip(box, native, strict=True))


def max_width(box):
    return max(x.hi - x.lo for x in box)


def budget_failure(width, bound):
    if width > e1e.WIDTH_BUDGET:
        return "width-budget"
    if bound > e1e.ERROR_BUDGET:
        return "error-budget"
    return None


def check_burgers_contraction(native, radius, ratio, grid):
    box = [Dyadic(Q(x) - radius, Q(x) + radius, grid) for x in native]
    abs_box = list(map(abs, box))
    for i, u in enumerate(box):
        slope_sum = 0
        for j in (i - 1, (i + 1) % len(box)):
            slope_sum += max(abs_box[i].hi, abs_box[j].hi)
            if abs_box[i].hi >= abs_box[j].lo:
                sign = [s for s, possible in ((-1, u.lo <= 0), (1, u.hi >= 0)) if possible]
                jump = u - box[j]
                slope_sum += max(0, *(s * d for s in sign for d in (jump.lo, jump.hi)))
        if ratio * slope_sum > 2:
            raise Rejected("contraction-guard")


def burgers_restart(dx, dt, old, stages, radius, grid, shared_radius):
    def guard(before, after, r):
        if 4 * shared_radius * dt <= dx:
            if max(map(abs, (*before, *after))) > shared_radius:
                raise Rejected("contraction-domain")
        else:
            check_burgers_contraction(before, r, dt / dx, grid)
    def distance(left, right):
        return sum(abs(x - y) for x, y in zip(left, right, strict=True))

    def fe(before, after, r):
        guard(before, after, r)
        return r + distance(burgers_fe(dx, dt, before), after)

    def blend(a, b, after, r):
        exact = mix(a, old, 1 - a, b)
        return a * radius + (1 - a) * r + distance(exact, after)

    first = stages[0]
    r = fe(old, first, radius)
    if len(stages) == 1:
        return r
    _, second, third_input, third, output = stages
    r = fe(first, second, r)
    r = blend(Q(3, 4), second, third_input, r)
    guard(third_input, third, r)
    local = ssprk_stages(dx, dt, old, burgers.EXACT_COEFFS)[-1]
    return radius + distance(local, output)


def run(initial, observe, checker, count, through_width=False):
    old = initial
    rows = []
    first_failure = None
    elapsed = 0.0
    for k in range(1, count + 1):
        output = observe(old)
        start = perf_counter()
        try:
            width, bound, growth, defect = checker(old, output)
            reason = budget_failure(width, bound)
        except Rejected as exc:
            elapsed += perf_counter() - start
            first_failure = first_failure or (k, exc.args[0])
            break
        elapsed += perf_counter() - start
        rows.append((width, bound, growth, defect))
        if reason:
            first_failure = first_failure or (k, reason)
            if not through_width or reason != "width-budget" or bound > e1e.ERROR_BUDGET:
                break
        old = output[-1]
    return rows, first_failure, elapsed


def show(label, result, details):
    rows, failure, elapsed = result
    widths = [w for w, _, _, _ in rows]
    ratios = [b / a for a, b in zip(widths, widths[1:]) if a]
    ls = [l for _, _, l, _ in rows if l is not None]
    defects = [d for _, _, _, d in rows if d is not None]
    def span(values):
        return f"{float(min(values)):.6g}..{float(max(values)):.6g}" if values else "—"
    def peak(values):
        return f"{float(max(values)):.6g}" if values else "—"
    outcome = f"{failure[0]-1}; {failure[1]}@{failure[0]}" if failure else str(len(rows))
    if label.endswith(" continued"):
        outcome += f" ({len(rows)} measured)"
    growth = span(ls or ratios)
    geom = (float(widths[-1] / widths[0])**(1 / (len(rows)-1))
            if len(rows) > 1 and widths[0] and not ls else None)
    if geom is not None:
        growth += f" ({geom:.6g})"
    print(f"| {label} | {outcome} | {peak(widths)} | {peak([b for _, b, _, _ in rows])} "
          f"| {growth} | {peak(defects)} | {elapsed:.3f} |", flush=True)
    if details is not None:
        prefixes = []
        previous = Q(0)
        for width, bound, lip, defect in rows:
            ratio = width / previous if previous else None
            prefixes.append([str(v) if v is not None else None
                             for v in (width, bound, ratio, lip, defect)])
            previous = width
        json.dump({"case": label, "failure": failure, "checker_seconds": elapsed,
                   "prefixes": prefixes}, details)
        details.write("\n")


def burgers_runs(count, details):
    n, dx = 64, 1.0 / 64
    initial = [0.5 + sin(2 * pi * (i + 0.5) * dx) for i in range(n)]
    a = max(map(lambda x: abs(Q(x)), initial))
    for cfl in (0.5, 0.25):
        dt = cfl * dx / float(a)
        if Q(dt) * a > Q(cfl) * Q(dx):
            dt = nextafter(dt, 0)
        for method in e1e.METHODS:
            ssprk = method == "ssprk3"

            def observe(old):
                return next(burgers.native_trace(dx, (dt,), old, ssprk))

            for p in (80, 112):
                grid = 2**p

                def singleton(x):
                    return Dyadic(Q(x), Q(x), grid)

                for technique in ("naive", "c"):
                    box, radius = list(map(singleton, initial)), Q(0)

                    def checker(old, output):
                        nonlocal box, radius
                        if not all(map(isfinite, output[-1])):
                            raise Rejected("nonfinite")
                        if any(words(a) != words(b) for a, b in zip(observe(old), output, strict=True)):
                            raise Rejected("word-binding")
                        if technique == "naive":
                            box = burgers.hull_step(singleton(dx), singleton(dt), box, ssprk)
                            return max_width(box), max_discrepancy(box, output[-1]), None, None
                        updated = burgers_restart(Q(dx), Q(dt), list(map(Q, old)),
                                                  [list(map(Q, s)) for s in output], radius, grid, a)
                        defect, radius = updated - radius, updated
                        return 2 * radius, radius, Q(1), defect

                    label = f"sine | {method} | {n} | {cfl:g} | {p} | {technique}"
                    show(label, run(initial, observe, checker, count), details)
                    if cfl == 0.5 and p == 80 and technique == "c":
                        radius = Q(0)
                        show(label + " continued", run(initial, observe, checker, count, True), details)


def hull(a, b):
    return Dyadic(min(a.lo, b.lo), max(a.hi, b.hi), a.scale)


def magnitude(x):
    return max(abs(x.lo), abs(x.hi))


def cell_derivatives(state, gamma, zero, one, half):
    rho, momentum, energy = state
    e1e.audit_endpoint(rho)
    gm1 = gamma - one
    p = gm1 * (energy - momentum * momentum / ((one + one) * rho))
    e1e.audit_endpoint(p)
    u = momentum / rho
    c2 = gamma * p / rho
    c = e1e.sqrt_hull(c2)
    d_u = (-u / rho, one / rho, zero)
    d_p = (gm1 * u * u * half, -gm1 * u, gm1)
    sign = Dyadic(Q(1 if u.lo > 0 else -1), Q(-1 if u.hi < 0 else 1), zero.scale)
    speed = abs(u) + c
    d_speed = tuple(sign * du + (gamma * dp - (c2 if j == 0 else zero)) / ((c + c) * rho)
                    for j, (du, dp) in enumerate(zip(d_u, d_p, strict=True)))
    d_flux = (
        (zero, one, zero),
        tuple(momentum * du + dp + (u if j == 1 else zero)
              for j, (du, dp) in enumerate(zip(d_u, d_p, strict=True))),
        tuple((energy + p) * du + u * (dp + (one if j == 2 else zero))
              for j, (du, dp) in enumerate(zip(d_u, d_p, strict=True))),
    )
    return speed, d_speed, d_flux


def stage_jacobian(dx, dt, box, gamma):
    zero, one, half = map(e1e.singleton, (0, 1, Q(1, 2)))
    n = len(box)
    assert n >= 3
    cells = [cell_derivatives(u, gamma, zero, one, half) for u in box]
    faces = []
    for i, (al, dl, fl) in enumerate(cells):
        j = (i + 1) % n
        ar, dr, fr = cells[j]
        if al.lo > ar.hi:
            dr = (zero,) * 3
        elif ar.lo > al.hi:
            dl = (zero,) * 3
        else:
            dl = tuple(hull(v, zero) for v in dl)
            dr = tuple(hull(v, zero) for v in dr)
        alpha = al.max_hull(ar)
        left, right = [], []
        for component, (l, r) in enumerate(zip(box[i], box[j], strict=True)):
            jump = r - l
            left.append(tuple(half * (f - jump * da + (alpha if k == component else zero))
                              for k, (f, da) in enumerate(zip(fl[component], dl, strict=True))))
            right.append(tuple(half * (f - jump * da - (alpha if k == component else zero))
                               for k, (f, da) in enumerate(zip(fr[component], dr, strict=True))))
        faces.append((left, right))
    ratio = e1e.singleton(dt) / e1e.singleton(dx)
    for i, ((a, b), (c, d)) in enumerate(zip(faces[-1:] + faces[:-1], faces, strict=True)):
        yield tuple(
            tuple(ratio * v for v in a[j]) +
            tuple((one if j == k else zero) + ratio * (u - v)
                  for k, (u, v) in enumerate(zip(b[j], c[j], strict=True))) +
            tuple(-ratio * v for v in d[j])
            for j in range(3))


def centered_stage(dx, dt, box, gamma, reach=True, lipschitz=False):
    jacobian = list(stage_jacobian(dx, dt, box, e1e.singleton(gamma)))
    bound = (max(sum(map(magnitude, row)) for block in jacobian for row in block)
             if lipschitz else None)
    if not reach:
        return None, bound

    center = [tuple(e1e.singleton((x.lo + x.hi) / 2) for x in cell) for cell in box]
    point = e1e.interval_step("fe", dx, dt, center, gamma)
    radii = [tuple((x.hi - x.lo) / 2 for x in cell) for cell in box]
    enclosure = []
    for i, (block, values) in enumerate(zip(jacobian, point, strict=True)):
        stencil = radii[i - 1] + radii[i] + radii[(i + 1) % len(box)]
        spreads = [sum(magnitude(a) * r for a, r in zip(row, stencil, strict=True))
                   for row in block]
        enclosure.append(tuple(v.round(v.lo - r, v.hi + r)
                               for v, r in zip(values, spreads, strict=True)))
    return enclosure, bound


def centered_step(method, dx, dt, box, gamma, lipschitz=False):
    def stage(u, final=False):
        return centered_stage(dx, dt, u, gamma, not (lipschitz and final), lipschitz)

    def blend(a, u, v):
        return e1e.blend(e1e.round_constant(a), u, e1e.round_constant(1 - a), v)

    first, l1 = stage(box, final=method == "fe")
    if method == "fe":
        return first, l1
    second, l2 = stage(first)
    last, l3 = stage(blend(Q(3, 4), box, second), final=True)
    if lipschitz:
        return None, Q(1, 3) + Q(2, 3) * l3 * (Q(3, 4) + Q(1, 4) * l2 * l1)
    return blend(Q(1, 3), box, last), None


def euler_runs(count, details):
    cases = (("wave", 16, 0.01, 8), ("wave", 64, 0.01, 16), ("shock", 16, 0.03, 6),
             ("wave", 16, 0.5, None), ("wave", 64, 0.5, None), ("shock", 16, 0.5, None))
    for kind, n, cfl, low_count in cases:
        initial, dx, dt, gamma = e1e.fixture(kind, n, cfl)
        for method in e1e.METHODS:
            def observe(old):
                return (e1e.machine_step(method, dx, dt, old, gamma),)

            for p in (80, 112):
                e1e.GRID = 2**p
                for technique in ("naive", "a", "c"):
                    box = [tuple(map(e1e.singleton, u)) for u in initial]
                    radius = Q(0)

                    def checker(old, output):
                        nonlocal box, radius
                        native = e1e.flatten(output[-1])
                        if not all(map(isfinite, native)):
                            raise Rejected("nonfinite")
                        if words(native) != words(e1e.flatten(observe(old)[-1])):
                            raise Rejected("word-binding")
                        if technique == "c":
                            point = [tuple(map(e1e.singleton, u)) for u in old]
                            around = [tuple(x.round(x.lo - radius, x.hi + radius) for x in u)
                                      for u in point]
                            _, lip = centered_step(method, dx, dt, around, gamma, lipschitz=True)
                            local = e1e.interval_step(method, dx, dt, point, gamma)
                            defect = max_discrepancy(e1e.flatten(local), native)
                            radius = Q(ceil((lip * radius + defect) * e1e.GRID), e1e.GRID)
                            return 2 * radius, radius, lip, defect
                        if technique == "a":
                            box, _ = centered_step(method, dx, dt, box, gamma)
                        else:
                            box = e1e.interval_step(method, dx, dt, box, gamma)
                        components = e1e.flatten(box)
                        return max_width(components), max_discrepancy(components, native), None, None

                    label = f"{kind} | {method} | {n} | {cfl:g} | {p} | {technique}"
                    show(label, run(initial, observe, checker, min(count, low_count or count)), details)


def check():
    e1e.check()
    burgers.short_control(False)
    burgers.short_control(True)
    u = [(Q(2), Q(1), Q(5, 4)), (Q(4), Q(2), Q(5, 2))] * 2
    box = [tuple(map(e1e.singleton, cell)) for cell in u]
    # Both Rusanov speed endpoints tie on a constant state.
    constant = [tuple(map(e1e.singleton, (1, 0, 1)))] * 4
    for method in e1e.METHODS:
        out, _ = centered_step(method, 1, 0, constant, 2)
        assert all(x.lo <= y.lo <= y.hi <= x.hi
                   for x, y in zip(e1e.flatten(out), e1e.flatten(constant), strict=True))
        _, lip = centered_step(method, 1, 0, constant, 2, lipschitz=True)
        assert lip == 1
    out, _ = centered_step("fe", Q(1, 4), Q(1, 32), box, 2)
    expected = [(Q(19, 8), Q(19, 16), Q(95, 64)),
                (Q(29, 8), Q(29, 16), Q(145, 64))] * 2
    assert all(x.lo <= y <= x.hi for x, y in zip(
        e1e.flatten(out), e1e.flatten(expected), strict=True))
    for eps in (Q(1, 2**30), -Q(1, 2**30)):
        perturbed = [(rho, m + (eps if i == 0 else 0), e) for i, (rho, m, e) in enumerate(u)]
        wide = [tuple(x.round(x.lo - abs(eps), x.hi + abs(eps)) for x in cell) for cell in box]
        out, _ = centered_step("fe", Q(1, 4), Q(1, 32), wide, 2)
        ref = e1e.interval_step("fe", Q(1, 4), Q(1, 32),
                                [tuple(map(e1e.singleton, cell)) for cell in perturbed], 2)
        assert all(x.lo <= y.lo <= y.hi <= x.hi
                   for x, y in zip(e1e.flatten(out), e1e.flatten(ref), strict=True))
    sonic = [tuple(map(e1e.singleton, (1, 0, e))) for e in (1, 2, 1, 2)]
    eps = Q(1, 2**30)
    wide = [(rho, m.round(-eps, eps), e) for rho, m, e in sonic]
    for method in e1e.METHODS:
        out, _ = centered_step(method, 1, Q(1, 8), wide, 2)
        for delta in (-eps, eps):
            point = [(rho, e1e.singleton(delta if i == 0 else 0), e)
                     for i, (rho, _, e) in enumerate(sonic)]
            ref = e1e.interval_step(method, 1, Q(1, 8), point, 2)
            assert all(x.lo <= y.lo <= y.hi <= x.hi
                       for x, y in zip(e1e.flatten(out), e1e.flatten(ref), strict=True))
    try:
        check_burgers_contraction([Q(-1), Q(2), Q(-1)], Q(0), Q(1, 4), 2**80)
    except Rejected as exc:
        assert exc.args == ("contraction-guard",)
    else:
        raise AssertionError("Burgers CFL 0.5 alone does not imply contraction")
    print("Centered exact trajectories, near-tie perturbations and contraction guard passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=("burgers", "euler", "check"))
    parser.add_argument("--steps", type=int, default=STEPS)
    parser.add_argument("--details", type=argparse.FileType("w"))
    args = parser.parse_args()
    if args.steps < 1:
        parser.error("--steps must be positive")
    if args.suite == "check":
        check()
    else:
        suites = {"burgers": burgers_runs, "euler": euler_runs}
        suites[args.suite](args.steps, args.details)


if __name__ == "__main__":
    main()
