"""Measure error-only first-order Euler horizons on E1W replay fixtures."""

import argparse
from fractions import Fraction as Q
from math import ceil, isfinite
from time import perf_counter

import e1w_study_oracle as e1w
from e1w_study_oracle import Rejected, e1e, words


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


def run(method, dx, dt, gamma, initial, advance, count):
    old = initial
    elapsed = 0.0
    peak = Q(0)
    widths, factors = [], []
    for k in range(1, count + 1):
        output = e1e.machine_step(method, dx, dt, old, gamma)
        start = perf_counter()
        try:
            native = e1e.flatten(output)
            if not all(map(isfinite, native)):
                raise Rejected("nonfinite")
            if words(native) != words(e1e.flatten(e1e.machine_step(method, dx, dt, old, gamma))):
                raise Rejected("word-binding")
            error, width, factor = advance(old, output)
        except Rejected as exc:
            return k - 1, str(exc), elapsed + perf_counter() - start, peak, widths, factors
        elapsed += perf_counter() - start
        peak = max(peak, error)
        widths.append(width)
        if factor is not None:
            factors.append(factor)
        if error > e1e.ERROR_BUDGET:
            return k - 1, "error-budget", elapsed, peak, widths, factors
        old = output
    return count, "step-limit", elapsed, peak, widths, factors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=("reference-wave", "shock"))
    parser.add_argument("n", type=int, choices=(16, 64))
    parser.add_argument("cfl", type=float, choices=(0.1, 0.5))
    parser.add_argument("method", choices=e1e.METHODS)
    parser.add_argument("technique", choices=("naive", "a", "c"))
    parser.add_argument("--steps", type=int, default=1000)
    args = parser.parse_args()
    if args.steps < 1:
        parser.error("--steps must be positive")
    fixture = e1w.reference_wave if args.case == "reference-wave" else (
        lambda n, cfl: e1e.fixture("shock", n, cfl))
    initial, dx, dt, gamma = fixture(args.n, args.cfl)
    checker = baseline(args.technique, args.method, dx, dt, gamma, initial)
    accepted, reason, elapsed, peak, widths, factors = run(
        args.method, dx, dt, gamma, initial, checker, args.steps)
    ratios = [b / a for a, b in zip(widths, widths[1:]) if a]
    span = factors or ratios
    growth = f"{float(min(span)):.8g}..{float(max(span)):.8g}" if span else "—"
    if ratios and not factors:
        growth += f" ({float(widths[-1] / widths[0])**(1 / (len(widths) - 1)):.8g})"
    rate = float((max(factors) - 1) / Q(dt)) if factors else float("nan")
    print(f"| {args.case} | {args.n} | {args.cfl:g} | {args.method} | {args.technique} "
          f"| {accepted} | {reason} | {float(peak):.7g} | {growth} | {rate:.7g} | {elapsed:.3f} |")


if __name__ == "__main__":
    main()
