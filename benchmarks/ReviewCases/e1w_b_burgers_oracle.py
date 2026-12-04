"""Exact controls and fixed qualification replay for the E1W-B proposal."""

import argparse
import json
from fractions import Fraction as Q
from math import isfinite, nextafter, pi, sin
from time import perf_counter

from e1i_burgers_oracle import EXACT_COEFFS, FLOAT_COEFFS, Rejected, native_trace
from e1p_propagation_oracle import step
from e1s_ssprk3_oracle import ssprk_stages, weighted_distance, words
from e1w_study_oracle import burgers_restart


BUDGET = Q(1, 2**38)
COEFF_WORDS = ("3fe8000000000000", "3fd0000000000000",
               "3fd5555555555555", "3fe5555555555555")
GRID = 2**80
MAX_WORK = 262144


def certify(method, dx, initial, records, count, budget, coeffs=FLOAT_COEFFS):
    """Yield exact weighted prefix bounds and defects for the accepted prefix."""
    n = len(initial)
    if not (1 <= n <= 4096 and 1 <= count <= 4096 and n * count <= MAX_WORK):
        raise Rejected("resource-limit", 0)
    if len(records) != count:
        raise Rejected("shape", 0)
    if method not in ("fe", "ssprk3"):
        raise Rejected("method", 0)
    if not all(map(isfinite, (dx, *initial))):
        raise Rejected("nonfinite", 0)
    if dx <= 0 or budget < 0 or max(budget.numerator.bit_length(),
                                    budget.denominator.bit_length()) > 2048:
        raise Rejected("invalid-parameters", 0)
    ssprk = method == "ssprk3"
    if ssprk and words(coeffs) != COEFF_WORDS:
        raise Rejected("coefficient-words", 0)

    width = Q(dx)
    old = initial
    shared_radius = max(abs(Q(x)) for x in old)
    radius = Q(0)
    for k, (dt, observed) in enumerate(records, 1):
        if len(observed) != (5 if ssprk else 1) or any(len(s) != n for s in observed):
            raise Rejected("shape", k)
        if not isfinite(dt) or any(not all(map(isfinite, s)) for s in observed):
            raise Rejected("nonfinite", k)
        if dt < 0:
            raise Rejected("invalid-parameters", k)
        time = Q(dt)
        if 2 * shared_radius * time > width:
            raise Rejected("cfl-cap", k)
        expected = next(native_trace(dx, (dt,), old, ssprk))
        if tuple(map(words, observed)) != tuple(map(words, expected)):
            raise Rejected("word-binding", k)
        try:
            updated = burgers_restart(width, time, list(map(Q, old)),
                                      [list(map(Q, s)) for s in observed],
                                      radius, GRID, shared_radius)
        except Rejected as exc:
            raise Rejected(exc.args[0], k) from exc
        bound = width * updated
        if bound > budget:
            raise Rejected("error-budget", k)
        yield bound, width * (updated - radius)
        old, radius = observed[-1], updated


def trace(method, dx, initial, ts):
    return list(zip(ts, native_trace(dx, ts, initial, method == "ssprk3"), strict=True))


def fixture(kind):
    n, dx = 64, 1.0 / 64
    if kind == "sine":
        initial = [0.5 + sin(2 * pi * (i + 0.5) * dx) for i in range(n)]
    elif kind == "square":
        initial = [1.0] * (n // 2) + [-1.0] * (n // 2)
    else:
        assert kind == "rough"
        initial = [((37 * i % 17) - 8) / 8 for i in range(n)]
    a = max(abs(Q(x)) for x in initial)
    dt = (0.5 * dx) / float(a)
    if 2 * a * Q(dt) > Q(dx):
        dt = nextafter(dt, 0)
    assert 2 * a * Q(dt) <= Q(dx)
    return initial, dx, dt


def exact_step(method, dx, dt, old):
    if method == "fe":
        return step(dx, dt, old)
    return ssprk_stages(dx, dt, old, EXACT_COEFFS)[-1]


def rejects(expected, *args, **kwargs):
    try:
        list(certify(*args, **kwargs))
    except Rejected as exc:
        assert exc.args == expected, exc.args
    else:
        raise AssertionError(f"expected {expected}")


def check():
    assert words(FLOAT_COEFFS) == COEFF_WORDS
    for method in ("fe", "ssprk3"):
        dx, initial = 3.0, [1.0, 2.0, 0.0]
        records = trace(method, dx, initial, [0.25, 0.125])
        rows = list(certify(method, dx, initial, records, 2, BUDGET))
        q = w = list(map(Q, initial))
        radius = Q(0)
        for (dt, stages), (bound, defect) in zip(records, rows, strict=True):
            local = exact_step(method, Q(dx), Q(dt), w)
            q = exact_step(method, Q(dx), Q(dt), q)
            w = list(map(Q, stages[-1]))
            assert defect == weighted_distance(Q(dx), local, w)
            radius += defect
            assert bound == radius and weighted_distance(Q(dx), q, w) <= radius
        assert rows[0][0] > 0
        assert list(certify(method, dx, initial, records, 2, rows[-1][0])) == rows
        rejects(("error-budget", 1), method, dx, initial, records, 2, Q(0))
        rejects(("shape", 0), method, dx, initial, records, 1, BUDGET)
        rejects(("resource-limit", 0), method, dx, initial, [], 4097, BUDGET)
        dt, stages = records[0]
        tampered = ([stages[0][0] + 1, *stages[0][1:]], *stages[1:])
        rejects(("word-binding", 1), method, dx, initial, [(dt, tampered)], 1, BUDGET)
        nonfinite = ([float("inf"), *stages[0][1:]], *stages[1:])
        rejects(("nonfinite", 1), method, dx, initial, [(dt, nonfinite)], 1, BUDGET)
        rejects(("shape", 1), method, dx, initial, [(dt, ([], *stages[1:]))], 1, BUDGET)
        rejects(("invalid-parameters", 1), method, dx, initial, [(-dt, stages)], 1, BUDGET)
        if method == "ssprk3":
            coeffs = (*FLOAT_COEFFS[:2], 0.25, FLOAT_COEFFS[3])
            rejects(("coefficient-words", 0), method, dx, initial, records, 2, BUDGET, coeffs)

        initial = [1., 1., -1., -1.]
        records = trace(method, 1., initial, [0.5, 0.25])
        (bound, defect), (last, _) = certify(method, 1., initial, records, 2, BUDGET)
        q = exact_step(method, Q(1), Q(1, 2), list(map(Q, initial)))
        assert bound == defect == weighted_distance(Q(1), q, records[0][1][-1])
        q2 = exact_step(method, Q(1), Q(1, 4), q)
        assert weighted_distance(Q(1), q2, records[1][1][-1]) <= last
        dt = nextafter(0.5, 1.)
        rejects(("cfl-cap", 1), method, 1., initial, trace(method, 1., initial, [dt]), 1, BUDGET)
        if method == "fe":
            assert q == [Q(1, 2), Q(1, 2), Q(-1, 2), Q(-1, 2)] and bound == 0

        for n in (1, 2):
            plateau = [1.] * n
            records = trace(method, 1., plateau, [0.5])
            assert list(certify(method, 1., plateau, records, 1, Q(0))) == [(0, 0)]

        initial = [-1., 2., -1.]
        records = trace(method, 1., initial, [0.25])
        rejects(("contraction-guard", 1), method, 1., initial, records, 1, BUDGET)

    lower, upper = [Q(-1), Q(7, 4), Q(-1)], [Q(-1), Q(2), Q(-1)]
    lower_next, upper_next = [step(Q(1), Q(1, 4), u) for u in (lower, upper)]
    assert lower[1] < upper[1] and lower_next[1] > upper_next[1]
    assert weighted_distance(1, lower_next, upper_next) > weighted_distance(1, lower, upper)
    assert list(certify("fe", 1., [-0.], [(0., ([-0.],))], 1, Q(0))) == [(0, 0)]
    rejects(("word-binding", 1), "fe", 1., [-0.], [(0., ([0.],))], 1, Q(0))
    initial, dx, dt = fixture("rough")
    rejects(("contraction-guard", 1), "fe", dx, initial, trace("fe", dx, initial, [dt]), 1, BUDGET)
    print("Exact, word-binding, budget and contraction controls passed.", flush=True)


def measure(details):
    count = 1000
    for kind, methods in (("sine", ("fe", "ssprk3")), ("square", ("fe", "ssprk3")),
                          ("rough", ("fe",))):
        initial, dx, dt = fixture(kind)
        for method in methods:
            records = trace(method, dx, initial, [dt] * count)
            rows, failure = [], None
            started = perf_counter()
            try:
                rows.extend(certify(method, dx, initial, records, count, BUDGET))
            except Rejected as exc:
                failure = exc.args
            elapsed = perf_counter() - started
            weighted, cell = ("—", "—")
            if rows:
                bound = rows[-1][0]
                weighted, cell = f"{float(bound):.8g}", f"{float(bound / Q(dx)):.8g}"
            outcome = f"{failure[0]}@{failure[1]}" if failure else "—"
            print(f"| {kind} | {method} | {len(rows)} | {outcome} "
                  f"| {weighted} | {cell} | {elapsed:.3f} |", flush=True)
            if details is not None:
                json.dump({"case": kind, "method": method, "dx_word": words([dx])[0],
                           "dt_word": words([dt])[0], "initial_words": words(initial),
                           "failure": failure, "checker_seconds": elapsed,
                           "prefixes": [[str(r), str(r / Q(dx)), str(d)] for r, d in rows]}, details)
                details.write("\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--measure", action="store_true")
    parser.add_argument("--details", type=argparse.FileType("w"))
    args = parser.parse_args()
    check()
    if args.measure:
        measure(args.details)
