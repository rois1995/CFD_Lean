"""Independent feasibility oracle for first-order uniform Euler E1E."""

from fractions import Fraction as Q
from math import floor, frexp, isfinite, isqrt, ldexp
from time import perf_counter

from e1i_burgers_oracle import Dyadic, Rejected
from e1s_ssprk3_oracle import words


PRECISION = 80
GRID = 2**PRECISION
MARGIN = Q(1, 2**24)
WIDTH_BUDGET = Q(1, 2**48)
ERROR_BUDGET = Q(1, 2**38)
METHODS = ("fe", "ssprk3")


def singleton(x):
    q = Q(x)
    return Dyadic(q, q, GRID)


def sqrt_hull(x):
    if x.lo < 0:
        raise Rejected("invalid-parameters")
    lower = Q(isqrt(floor(x.lo * GRID**2)), GRID)
    upper = Q(isqrt(floor(x.hi * GRID**2)), GRID)
    if upper**2 != x.hi:
        upper += Q(1, GRID)
    assert 0 <= lower <= upper and lower**2 <= x.lo and x.hi <= upper**2
    return Dyadic(lower, upper, GRID)


def sqrt_binary64(x):
    """Round the square root by testing the squared midpoint on its binary64 grid."""
    if not isfinite(x) or x < 0:
        raise Rejected("invalid-parameters")
    if x == 0:
        return x
    # The square root of every positive finite binary64 word is normal.
    exponent = (frexp(x)[1] - 1) // 2 - 52
    scaled = Q(x) * Q(2)**(-2 * exponent)
    lower = isqrt(floor(scaled))
    midpoint2 = Q(2 * lower + 1, 2)**2
    rounded = lower + (scaled > midpoint2 or (scaled == midpoint2 and lower % 2 == 1))
    return ldexp(float(rounded), exponent)


def primitives(gamma, state, const, root, audit):
    rho, momentum, energy = state
    audit(rho)
    pressure = (gamma - const(1)) * (energy - momentum * momentum / (const(2) * rho))
    audit(pressure)
    velocity = momentum / rho
    flux = (momentum, momentum * velocity + pressure, (energy + pressure) * velocity)
    speed = abs(velocity) + root(gamma * pressure / rho)
    return flux, speed


def euler(dx, dt, old, gamma, const, root, audit, maximum):
    # Every old cell is a face endpoint, including both endpoints of a one-cell face.
    flux_speed = [primitives(gamma, u, const, root, audit) for u in old]
    half = const(Q(1, 2))
    faces = []
    for i, left in enumerate(old):
        j = (i + 1) % len(old)
        fl, al = flux_speed[i]
        fr, ar = flux_speed[j]
        dissipation = maximum(al, ar) * half
        faces.append(tuple(half * (f + g) - dissipation * (r - l)
                           for f, g, l, r in zip(fl, fr, left, old[j], strict=True)))
    ratio = dt / dx
    return [tuple(q - ratio * (a - b) for q, a, b in zip(u, faces[i], faces[i-1], strict=True))
            for i, u in enumerate(old)]


def blend(a, u, b, v):
    return [tuple(a * x + b * y for x, y in zip(l, r, strict=True))
            for l, r in zip(u, v, strict=True)]


def advance(method, dx, dt, u, gamma, const, root, audit, maximum):
    def stage(old):
        return euler(dx, dt, old, gamma, const, root, audit, maximum)

    first = stage(u)
    if method == "fe":
        return first
    assert method == "ssprk3"
    third_input = blend(const(Q(3, 4)), u, const(Q(1, 4)), stage(first))
    return blend(const(Q(1, 3)), u, const(Q(2, 3)), stage(third_input))


def audit_endpoint(d):
    if d.lo < MARGIN:
        raise Rejected("invalid-parameters")


def round_constant(q):
    return singleton(0).round(Q(q), Q(q))


def no_check(_):
    pass


def interval_step(method, dx, dt, box, gamma):
    return advance(method, singleton(dx), singleton(dt), box, singleton(gamma),
                   round_constant, sqrt_hull, audit_endpoint, Dyadic.max_hull)


def machine_step(method, dx, dt, state, gamma):
    return advance(method, dx, dt, state, gamma, float, sqrt_binary64, no_check,
                   lambda a, b: b if a <= b else a)


def native_trace(method, dx, timesteps, initial, gamma):
    old = initial
    outputs = []
    for dt in timesteps:
        old = machine_step(method, dx, dt, old, gamma)
        outputs.append(old)
    return outputs


def flatten(state):
    return [q for u in state for q in u]


def certify(method, dx, timesteps, initial, outputs, gamma):
    n, count = len(initial), len(timesteps)
    if len(outputs) != count or any(len(u) != 3 for u in initial):
        raise Rejected("shape", 0)
    if not (1 <= n <= 1024 and 1 <= count <= 256 and 3*n*count <= 262144):
        raise Rejected("resource-limit", 0)
    if not all(map(isfinite, (dx, gamma, *flatten(initial)))):
        raise Rejected("nonfinite", 0)
    if dx < MARGIN or gamma <= 1:
        raise Rejected("invalid-parameters", 0)
    old = initial
    box = [tuple(map(singleton, state)) for state in initial]
    reports = []
    for k, (dt, output) in enumerate(zip(timesteps, outputs, strict=True), 1):
        if not isfinite(dt):
            raise Rejected("nonfinite", k)
        if dt < 0:
            raise Rejected("invalid-parameters", k)
        if len(output) != n or any(len(u) != 3 for u in output):
            raise Rejected("shape", k)
        if not all(map(isfinite, flatten(output))):
            raise Rejected("nonfinite", k)
        expected = machine_step(method, dx, dt, old, gamma)
        if words(flatten(output)) != words(flatten(expected)):
            raise Rejected("word-binding", k)
        try:
            box = interval_step(method, dx, dt, box, gamma)
        except Rejected as exc:
            raise Rejected(exc.args[0], k) from exc
        width = max(d.hi - d.lo for d in flatten(box))
        bound = max(max(abs(Q(w) - d.lo), abs(Q(w) - d.hi))
                    for w, d in zip(flatten(output), flatten(box), strict=True))
        if width > WIDTH_BUDGET:
            raise Rejected("width-budget", k)
        if bound > ERROR_BUDGET:
            raise Rejected("error-budget", k)
        reports.append((box, width, bound))
        old = output
    return reports


def conserved(gamma, rho, velocity, pressure):
    momentum = rho * velocity
    return (rho, momentum, pressure / (gamma - 1.0) + 0.5 * rho * velocity * velocity)


def fixture(kind, n, planning_cfl=None):
    gamma, cfl = (1.4, 0.03) if kind == "shock" else (2.0, 0.01)
    if planning_cfl is not None:
        cfl = planning_cfl
    if kind == "wave":
        # A smooth dyadic profile periodic through the second derivative.
        xs = [(i + 0.5) / n for i in range(n)]
        primitive = [(1.0 + x*x*(1.0-x)*(1.0-x), 0.25, 1.0) for x in xs]
    elif kind == "shock":
        primitive = [(1., 0., 1.) if 2*i < n else (0.125, 0., 0.1) for i in range(n)]
    else:
        assert kind == "vacuum"
        primitive = [(2.0**-25, 0., 2.0**-25)] * n
    initial = [conserved(gamma, *v) for v in primitive]
    speed = max(primitives(gamma, u, float, sqrt_binary64, no_check)[1] for u in initial)
    dx = 1.0 / n
    return initial, dx, (cfl * dx) / speed, gamma


def expected_failure(reason, callback):
    try:
        callback()
    except Rejected as exc:
        assert exc.args == reason, exc.args
    else:
        raise AssertionError(f"expected {reason}")


def rational_control(method, initial, ts, expected_state):
    gamma, dx = 2., 0.25
    outputs = native_trace(method, dx, ts, initial, gamma)
    reports = certify(method, dx, ts, initial, outputs, gamma)

    def exact_root(q):
        root = Q(isqrt(q.numerator), isqrt(q.denominator))
        assert root**2 == q
        return root

    exact = [tuple(map(Q, u)) for u in initial]
    for dt, output, (box, _, bound) in zip(ts, outputs, reports, strict=True):
        exact = advance(method, Q(dx), Q(dt), exact, Q(gamma), Q, exact_root, no_check, max)
        assert exact == expected_state
        for q, w, d in zip(flatten(exact), flatten(output), flatten(box), strict=True):
            assert d.lo <= q <= d.hi and abs(Q(w) - q) <= bound


def report(kind, n, steps, method):
    initial, dx, dt, gamma = fixture(kind, n)
    ts = [dt] * steps
    output = native_trace(method, dx, ts, initial, gamma)
    started = perf_counter()
    reports = certify(method, dx, ts, initial, output, gamma)
    print(f"{kind} {method} N={n} K={steps} p={PRECISION} outcome=accepted "
          f"first_width={float(reports[0][1]):.6g} max_width={float(max(w for _, w, _ in reports)):.6g} "
          f"max_bound={float(max(b for _, _, b in reports)):.6g} oracle_s={perf_counter()-started:.3f}")


def check():
    assert sqrt_hull(singleton(Q(9, 4))).lo == sqrt_hull(singleton(Q(9, 4))).hi == Q(3, 2)
    root2 = sqrt_hull(singleton(2))
    assert root2.lo**2 < 2 < root2.hi**2 and root2.hi - root2.lo == Q(1, GRID)
    assert sqrt_hull(singleton(0)).lo == sqrt_hull(singleton(0)).hi == 0
    expected_failure(("invalid-parameters",), lambda: sqrt_hull(Dyadic(Q(-1), Q(4), GRID)))
    assert words([sqrt_binary64(x) for x in (0., -0., 1., 2., 2.**-1074)]) == (
        "0000000000000000", "8000000000000000", "3ff0000000000000",
        "3ff6a09e667f3bcd", "1e60000000000000")
    nonphysical_box = (singleton(1), Dyadic(Q(0), Q(2), GRID), singleton(1))
    expected_failure(("invalid-parameters",),
                     lambda: interval_step("fe", 1, 1, [nonphysical_box], 2))
    adverse_stage = [tuple(map(singleton, u)) for u in ((0.5, 0, 0.5), (2, 0, 2))]
    first = interval_step("fe", 1, 2, adverse_stage, 2)
    assert min(u[0].hi for u in first) < 0
    expected_failure(("invalid-parameters",),
                     lambda: interval_step("ssprk3", 1, 2, adverse_stage, 2))
    margin_state = [(float(MARGIN), 0., float(MARGIN))]
    at_margin = native_trace("fe", 1., [0.03125], margin_state, 2.)
    certify("fe", 1., [0.03125], margin_state, at_margin, 2.)
    # For alternating cells the mean physical fluxes cancel. Only Rusanov diffusion remains.
    rational_control("fe", [(2., 1., 1.25), (4., 2., 2.5)] * 2, [0.03125],
                     [(Q(19, 8), Q(19, 16), Q(95, 64)), (Q(29, 8), Q(29, 16), Q(145, 64))] * 2)

    initial, dx, dt, gamma = fixture("vacuum", 8)
    for method in METHODS:
        rational_control(method, [(2., 1., 1.25)] * 4, [0.03125] * 2, [(Q(2), Q(1), Q(5, 4))] * 4)
        vacuum = native_trace(method, dx, [dt], initial, gamma)
        expected_failure(("invalid-parameters", 1),
                         lambda: certify(method, dx, [dt], initial, vacuum, gamma))
        report("wave", 16, 8, method)
        report("shock", 16, 6, method)

    initial, dx, dt, gamma = fixture("wave", 16)
    output = native_trace("ssprk3", dx, [dt, dt], initial, gamma)
    rho, momentum, energy = output[1][0]
    output[1][0] = (rho, momentum, -energy)
    expected_failure(("word-binding", 2),
                     lambda: certify("ssprk3", dx, [dt, dt], initial, output, gamma))
    output[1][0] = (rho, momentum, float("inf"))
    expected_failure(("nonfinite", 2),
                     lambda: certify("ssprk3", dx, [dt, dt], initial, output, gamma))
    for method, rejected_at in zip(METHODS, (19, 11), strict=True):
        u, dx, dt, gamma = fixture("wave", 16, planning_cfl=0.5)
        ts = [dt] * 24
        output = native_trace(method, dx, ts, u, gamma)
        started = perf_counter()
        expected_failure(("width-budget", rejected_at),
                         lambda: certify(method, dx, ts, u, output, gamma))
        print(f"wave-cfl-0.5 {method} N=16 K=24 p={PRECISION} outcome=rejected "
              f"reason=width-budget prefix={rejected_at} oracle_s={perf_counter()-started:.3f}")

    expected_failure(("resource-limit", 0), lambda: certify("fe", dx, [], initial, [], gamma))
    expected_failure(("invalid-parameters", 0),
                     lambda: certify("fe", dx, [dt], initial, [initial], 1.))
    print("Square-root, rational trajectory, pressure box, near-vacuum and word controls passed.")


def write_cases(directory):
    import json

    directory.mkdir(parents=True, exist_ok=True)
    for kind, n, steps, gamma, cfl, fields in (
        ("wave", 16, 8, 2, 0.01, ("1 + x*x*(1-x)*(1-x)", "1/4", "1")),
        ("wave-cfl-0.5", 16, 24, 2, 0.5, ("1 + x*x*(1-x)*(1-x)", "1/4", "1")),
        ("shock", 16, 6, 1.4, 0.03, ("if x < 1/2 then 1 else 0.125", "0",
                                   "if x < 1/2 then 1 else 0.1")),
        ("vacuum", 8, 1, 2, 0.01, ("1/33554432", "0", "1/33554432")),
    ):
        for method in METHODS:
            rho, velocity, pressure = fields
            case = {
                "schema_version": 1,
                "model": {"name": "euler", "gamma": gamma},
                "mesh": {"cells": n, "grading": {"kind": "uniform"}},
                "initial_condition": {"sampling": {"kind": "center"}, "density": rho,
                                      "velocity": velocity, "pressure": pressure},
                "scheme": {"reconstruction": "first-order"},
                "time": {"integrator": method, "policy": "fixed", "steps": steps,
                         "cfl": cfl, "cfl_max": 0.9},
                "output": {"snapshot_every": 32},
            }
            (directory / f"e1e-{kind}-{method}.json").write_text(json.dumps(case, indent=2) + "\n")

    source = directory / "e1e-wave-ssprk3.json"
    for variant, policy, stop in (
        ("zero", "fixed", {"steps": 0}),
        ("fixed-time", "fixed", {"final_time": 0.001}),
        ("adaptive", "adaptive", {"final_time": 0.001}),
    ):
        case = json.loads(source.read_text())
        time = case["time"]
        del time["steps"]
        time.update(policy=policy, **stop)
        (directory / f"e1e-wave-{variant}.json").write_text(json.dumps(case, indent=2) + "\n")



if __name__ == "__main__":
    import argparse
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--measure", action="store_true")
    parser.add_argument("--write-cases", type=Path)
    args = parser.parse_args()
    check()
    if args.measure:
        for method in METHODS:
            report("wave", 64, 16, method)
    if args.write_cases:
        write_cases(args.write_cases)
