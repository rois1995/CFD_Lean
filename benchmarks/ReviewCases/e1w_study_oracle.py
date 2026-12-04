"""Measure interval wrapping on the fixed E1E and Burgers control fixtures."""

import argparse
import json
from fractions import Fraction as Q
from math import isfinite, nextafter, pi, sin
from time import perf_counter

import e1e_euler_oracle as e1e
import e1i_burgers_oracle as burgers
from e1i_burgers_oracle import Dyadic, Rejected
from e1p_propagation_oracle import step as burgers_fe
from e1s_ssprk3_oracle import mix, words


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
    def fe(before, after, r):
        if 4 * shared_radius * dt <= dx:
            if max(map(abs, (*before, *after))) > shared_radius:
                raise Rejected("contraction-domain")
        else:
            check_burgers_contraction(before, r, dt / dx, grid)
        exact = burgers_fe(dx, dt, before)
        return r + sum(abs(x - y) for x, y in zip(exact, after, strict=True))

    def blend(a, b, after, r):
        exact = mix(a, old, 1 - a, b)
        return a * radius + (1 - a) * r + sum(
            abs(x - y) for x, y in zip(exact, after, strict=True))

    first = stages[0]
    r = fe(old, first, radius)
    if len(stages) == 1:
        return r
    _, second, third_input, third, output = stages
    r = fe(first, second, r)
    r = blend(Q(3, 4), second, third_input, r)
    r = fe(third_input, third, r)
    return blend(Q(1, 3), third, output, r)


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
            first_failure = first_failure or (k, exc.args[0])
            break
        elapsed += perf_counter() - start
        rows.append((width, bound, growth, defect))
        if reason:
            first_failure = first_failure or (k, reason)
            if not through_width or reason != "width-budget" or bound > e1e.ERROR_BUDGET:
                break
        old = output[-1]
    else:
        return rows, first_failure, elapsed
    if len(rows) < k:
        elapsed += perf_counter() - start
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
    growth = span(ls or ratios)
    geom = (float(widths[-1] / widths[0])**(1 / (len(rows)-1))
            if len(rows) > 1 and widths[0] and not ls else None)
    if geom is not None:
        growth += f" ({geom:.6g})"
    print(f"| {label} | {outcome} | {peak(widths)} | {peak([b for _, b, _, _ in rows])} "
          f"| {growth} | {peak(defects)} | {elapsed:.3f} |", flush=True)
    if details is not None:
        json.dump({"case": label, "failure": failure, "checker_seconds": elapsed,
                   "prefixes": [[str(v) if v is not None else None for v in row] for row in rows]},
                  details)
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=("burgers",))
    parser.add_argument("--steps", type=int, default=STEPS)
    parser.add_argument("--details", type=argparse.FileType("w"))
    args = parser.parse_args()
    if args.steps < 1:
        parser.error("--steps must be positive")
    burgers_runs(args.steps, args.details)


if __name__ == "__main__":
    main()
