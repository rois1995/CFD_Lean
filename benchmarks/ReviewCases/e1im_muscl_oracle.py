"""Independent E1I-M feasibility fixtures using the accepted E1M and E1I-B oracles."""

from fractions import Fraction as Q

from e1i_burgers_oracle import Dyadic, Rejected
from e1m_limiter_oracle import LIMITERS, ROUNDED, ROUNDED_STATE, exact_slope, exact_step, native_slope, native_step, words
from e1s_ssprk3_oracle import mix

METHODS = ("fe", "ssprk2", "ssprk3")
PRECISION = 80
WIDTH_BUDGET = Q(1, 2**56)
ERROR_BUDGET = Q(1, 2**44)


def singleton(value):
    q = Q(value)
    return Dyadic(q, q, 2**PRECISION)


def advance(method, euler, blend, old):
    first = euler(old)
    if method == "fe":
        return first
    second = euler(first)
    if method == "ssprk2":
        return blend(Q(1, 2), old, Q(1, 2), second)
    stage = euler(blend(Q(3, 4), old, Q(1, 4), second))
    return blend(Q(1, 3), old, Q(2, 3), stage)


def minimum(a, b):
    return -(-a).max_hull(-b)


def interval_euler(limiter, dx, dt, old):
    zero, two = singleton(0), singleton(2)
    n = len(old)
    differences = [(c - old[i-1], old[(i+1) % n] - c) for i, c in enumerate(old)]
    products = []
    if limiter in ("vanLeer", "vanAlbada"):
        products = [a*b for a, b in differences]
        if any(ab.lo <= 0 < ab.hi for ab in products):
            raise Rejected("undecided-sign")

    def minmod(a, b):
        return zero.max_hull(minimum(a, b)) + minimum(zero, a.max_hull(b))

    def slope(i, a, b):
        if limiter == "none":
            return (a+b)/two
        if limiter == "minmod":
            return minmod(a, b)
        if limiter == "mc":
            return minmod(minmod(two*a, two*b), (a+b)/two)
        if limiter == "superbee":
            x, y = minmod(two*a, b), minmod(a, two*b)
            return zero.max_hull(x.max_hull(y)) + minimum(zero, minimum(x, y))
        ab = products[i]
        if ab.hi <= 0:
            return zero
        if limiter == "vanLeer":
            return two*ab/(a+b)
        assert limiter == "vanAlbada"
        return ab*(a+b)/(a*a+b*b)

    half = [slope(i, a, b)/two for i, (a, b) in enumerate(differences)]
    faces = []
    for i, c in enumerate(old):
        j = (i+1) % n
        a, b = c+half[i], old[j]-half[j]
        faces.append((a*a/two + b*b/two)/two - abs(a).max_hull(abs(b))/two * (b-a))
    return [c + dt * (-(faces[i]-faces[i-1])/dx) for i, c in enumerate(old)]


def interval_blend(a, x, b, y):
    grid = singleton(0)
    return mix(grid.round(a, a), x, grid.round(b, b), y)


def native_trace(limiter, method, dx, timesteps, initial):
    old = tuple(map(float, initial))
    trace = []
    for dt in timesteps:
        old = advance(method, lambda u: native_step(limiter, float(dx), float(dt), u),
                      lambda a, x, b, y: mix(float(a), x, float(b), y), old)
        trace.append(old)
    return trace


def enclosure(limiter, method, dx, timesteps, initial, observed=None):
    native = native_trace(limiter, method, dx, timesteps, initial)
    if observed is None:
        observed = native
    box = list(map(singleton, initial))
    reports = []
    for k, (t, out, expected) in enumerate(zip(timesteps, observed, native, strict=True), 1):
        if words(out) != words(expected):
            raise Rejected("word-binding", k)
        try:
            box = advance(method, lambda u: interval_euler(limiter, singleton(dx), singleton(t), u),
                          interval_blend, box)
        except Rejected as failure:
            raise Rejected(failure.args[0], k) from failure
        width = max(i.hi-i.lo for i in box)
        bound = max(max(abs(Q(w)-i.lo), abs(Q(w)-i.hi)) for w, i in zip(out, box, strict=True))
        if width > WIDTH_BUDGET or bound > ERROR_BUDGET:
            raise Rejected("budget", k)
        reports.append((box, width, bound))
    return reports


def expect_rejection(reason, prefix, *args):
    try:
        enclosure(*args)
    except Rejected as failure:
        assert failure.args == (reason, prefix), failure.args
        return
    raise AssertionError(f"expected {reason} at prefix {prefix}")


def exact_replay(limiter, method, dx, timesteps, initial):
    native = native_trace(limiter, method, dx, timesteps, initial)
    reports = enclosure(limiter, method, dx, timesteps, initial, native)
    exact = tuple(map(Q, initial))
    for dt, out, (box, _, bound) in zip(timesteps, native, reports, strict=True):
        exact = advance(method, lambda u: exact_step(limiter, dx, dt, u), mix, exact)
        for q, w, interval in zip(exact, out, box, strict=True):
            assert interval.lo <= q <= interval.hi and abs(Q(w)-q) <= bound
    return reports


def guard_products(state):
    return [(u - state[i-1]) * (state[(i+1) % len(state)] - u) for i, u in enumerate(state)]


def check():
    dt = [Q(1, 16), Q(1, 32)]
    for limiter, (first_words, first_exact) in zip(LIMITERS, ROUNDED, strict=True):
        assert words(native_trace(limiter, "fe", 3, dt, ROUNDED_STATE)[0]) == tuple(first_words.split())
        assert exact_step(limiter, 3, dt[0], ROUNDED_STATE) == tuple(map(Q, first_exact.split()))
        for method in METHODS:
            if (limiter, method) == ("vanAlbada", "ssprk3"):
                # The nonlinear rational denominator grows sharply after six stages.
                exact_replay(limiter, method, 3, dt[:1], ROUNDED_STATE)
                exact_replay(limiter, method, 3, dt, [-2, 1])
                reports = enclosure(limiter, method, 3, dt, ROUNDED_STATE)
            else:
                reports = exact_replay(limiter, method, 3, dt, ROUNDED_STATE)
            assert len(reports) == 2
            print(f"{limiter} {method}: width={max(w for _, w, _ in reports)} "
                  f"bound={max(e for _, _, e in reports)}")

    plateau = [0.3]*5 + [0.7]
    plateau_dt = [Q(1, 4)]*3
    for limiter in LIMITERS[:4]:
        exact_replay(limiter, "fe", 3, plateau_dt, plateau)
    transition = list(map(Q, ("-5/8", "-11/16", "15/16", "5/8", "-15/16")))
    for limiter in LIMITERS[4:]:
        assert len(enclosure(limiter, "fe", 3, plateau_dt[:1], plateau)) == 1
        expect_rejection("undecided-sign", 2, limiter, "fe", 3, plateau_dt, plateau)
        dx = 1.0/6
        stage_dt = (0.125*dx)/0.7
        expect_rejection("undecided-sign", 2, limiter, "fe", dx, [stage_dt]*3, plateau)
        constant = enclosure(limiter, "fe", 1, [Q(1, 8)]*2, [0.5]*3)
        assert all(w == 0 and e == 0 for _, w, e in constant)

        before = guard_products(transition)
        after = guard_products(exact_step(limiter, 1, Q(1, 8), transition))
        assert all(before[i] < 0 < after[i] for i in (0, 1))
        exact_replay(limiter, "fe", 1, [Q(1, 8)]*2, transition)

        h = 2.0**-540
        assert native_slope(limiter, h, h) == 0 and exact_slope(limiter, Q(h), Q(h)) == Q(h)
        expect_rejection("undecided-sign", 1, limiter, "fe", h, [Q(1, 16)], [0, h, 2*h, 0])

    tampered = native_trace("minmod", "fe", 3, dt, ROUNDED_STATE)
    tampered[1] = (-tampered[1][0], *tampered[1][1:])
    expect_rejection("word-binding", 2, "minmod", "fe", 3, dt, ROUNDED_STATE, tampered)
    print("Signed, plateau, guard-transition, underflow and word-binding controls passed")


if __name__ == "__main__":
    check()
