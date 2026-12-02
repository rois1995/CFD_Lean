"""E1M proposal oracle: independent exact and ordered binary64 one-step replay."""

from fractions import Fraction as Q
from math import isfinite
from struct import pack
from time import perf_counter


LIMITERS = ("none", "minmod", "mc", "superbee", "vanLeer", "vanAlbada")
ROUNDED_STATE = (-2.0, -1.0, 1.0, 4.0, 0.0, -1.5)
ROUNDED_BUDGET = Q(1, 2**49)


def exact_slope(limiter, a, b):
    if limiter == "none":
        return (a + b) / 2
    if a * b <= 0:
        return Q(0)
    x, y = abs(a), abs(b)
    if limiter == "minmod":
        magnitude = min(x, y)
    elif limiter == "mc":
        magnitude = min(2 * x, 2 * y, (x + y) / 2)
    elif limiter == "superbee":
        magnitude = max(min(2 * x, y), min(x, 2 * y))
    elif limiter == "vanLeer":
        magnitude = 2 * x * y / (x + y)
    else:
        assert limiter == "vanAlbada"
        magnitude = x * y * (x + y) / (x**2 + y**2)
    return magnitude if a > 0 else -magnitude


def exact_step(limiter, dx, dt, state):
    x, t = Q(dx), Q(dt)
    u = tuple(map(Q, state))
    n = len(u)
    half_slopes = [
        exact_slope(limiter, c - u[i - 1], u[(i + 1) % n] - c) / 2
        for i, c in enumerate(u)
    ]
    flux = []
    for i, c in enumerate(u):
        j = (i + 1) % n
        left, right = c + half_slopes[i], u[j] - half_slopes[j]
        flux.append((left**2 + right**2) / 4
                    - max(abs(left), abs(right)) * (right - left) / 2)
    return tuple(c - (t / x) * (flux[i] - flux[i - 1]) for i, c in enumerate(u))


def native_max(a, b):
    return b if a <= b else a


def native_min(a, b):
    return -native_max(-a, -b)


def native_minmod(a, b):
    return native_max(0.0, native_min(a, b)) + native_min(0.0, native_max(a, b))


def native_slope(limiter, a, b):
    if limiter == "none":
        return (a + b) / 2.0
    if limiter == "minmod":
        return native_minmod(a, b)
    if limiter == "mc":
        return native_minmod(native_minmod(2.0 * a, 2.0 * b), (a + b) / 2.0)
    if limiter == "superbee":
        x, y = native_minmod(2.0 * a, b), native_minmod(a, 2.0 * b)
        return native_max(0.0, native_max(x, y)) + native_min(0.0, native_min(x, y))
    assert limiter in ("vanLeer", "vanAlbada")
    product = a * b
    if not product > 0.0:
        return 0.0
    if limiter == "vanLeer":
        return (2.0 * product) / (a + b)
    return (product * (a + b)) / (a * a + b * b)


def native_step(limiter, dx, dt, u):
    n = len(u)
    half_slopes = [
        native_slope(limiter, c - u[i - 1], u[(i + 1) % n] - c) / 2.0
        for i, c in enumerate(u)
    ]
    flux = []
    for i, c in enumerate(u):
        j = (i + 1) % n
        left, right = c + half_slopes[i], u[j] - half_slopes[j]
        flux.append((left * left / 2.0 + right * right / 2.0) / 2.0
                    - (native_max(abs(left), abs(right)) / 2.0) * (right - left))
    return tuple(c + dt * (-(flux[i] - flux[i - 1]) / dx) for i, c in enumerate(u))


def words(values):
    return tuple(pack(">d", value).hex() for value in values)


def error(actual, reference):
    return max(abs(Q(a) - r) for a, r in zip(actual, reference, strict=True))


# Each row pins the binary64 output words and the independently associated rational cells.
ROUNDED = (
    ("bfffc15555555555 bfef00aaaaaaaaab 3fef000000000000 400ed92aaaaaaaab 3fc5455555555555 bff8995555555555",
     "-6097/3072 -11905/12288 31/32 47383/12288 1021/6144 -4723/3072"),
    ("bfffaeaaaaaaaaab bfef400000000000 3fef4aaaaaaaaaab 400e64aaaaaaaaab 3fca200000000000 bff8640000000000",
     "-6083/3072 -125/128 751/768 11671/3072 209/1024 -1561/1024"),
    ("bfffd6aaaaaaaaab bfef02aaaaaaaaab 3feed80000000000 400eac8000000000 3fc8b00000000000 bff8830000000000",
     "-6113/3072 -2977/3072 987/1024 15705/4096 395/2048 -6275/4096"),
    ("c000000000000000 bfeecaaaaaaaaaab 3fee6aaaaaaaaaab 400ed55555555555 3fc8555555555555 bff8855555555555",
     "-2 -739/768 365/384 185/48 73/384 -1177/768"),
    ("bfffc925ed097b42 bfef1a5bc7dea00c 3feeefe1a8c536fe 400e95170c0b9f4c 3fc949745d1745d1 bff874f9a723f78a",
     "-219703/110592 -41989/43200 8353/8640 2220281/580800 8901/45056 -378789/247808"),
    ("bfffbe4b17e4b17e bfef2bceccadc6ec 3fef04fd1c9e96b6 400e830b04b4102c 3fc9bea1e04c4f1d bff86c36558560a3",
     "-9523/4800 -65849/67600 7561/7800 164874215/43228848 5873/29200 -13014859/8526400"),
)


def expected_acceptance(limiter, dx, dt, state, observed, budget):
    if (not state or len(observed) != len(state) or not all(map(isfinite, (dx, dt, *state, *observed)))
            or dx <= 0.0 or dt < 0.0 or budget < 0):
        return False
    return (words(observed) == words(native_step(limiter, dx, dt, state))
            and error(observed, exact_step(limiter, dx, dt, state)) <= budget)


def check():
    for limiter, (expected_words, expected_exact) in zip(LIMITERS, ROUNDED, strict=True):
        u, dx, dt = ROUNDED_STATE, 3.0, 0.0625
        observed = native_step(limiter, dx, dt, u)
        exact = exact_step(limiter, dx, dt, u)
        assert words(observed) == tuple(expected_words.split())
        assert exact == tuple(map(Q, expected_exact.split()))
        assert expected_acceptance(limiter, dx, dt, u, observed, ROUNDED_BUDGET)
        assert not expected_acceptance(limiter, dx, dt, u, observed, Q(0))
        assert not expected_acceptance(limiter, dx, dt, u, observed[:-1], ROUNDED_BUDGET)
        assert not expected_acceptance(limiter, dx, dt, u, (float("inf"), *observed[1:]), ROUNDED_BUDGET)
        assert not expected_acceptance(limiter, dx, dt, u, (0.0, *observed[1:]), ROUNDED_BUDGET)
        assert not expected_acceptance(limiter, float("nan"), dt, u, observed, ROUNDED_BUDGET)
        assert not expected_acceptance(limiter, dx, dt, (float("nan"), *u[1:]), observed, ROUNDED_BUDGET)
        assert not expected_acceptance(limiter, 0.0, dt, u, observed, ROUNDED_BUDGET)
        assert not expected_acceptance(limiter, dx, -dt, u, observed, ROUNDED_BUDGET)
        assert not expected_acceptance(limiter, dx, dt, (), (), Q(0))
        assert not expected_acceptance(limiter, dx, dt, u, observed, -ROUNDED_BUDGET)
        assert expected_acceptance(limiter, dx, dt, (1.0,), (1.0,), Q(0))
        pair = (1.0, 2.0)
        pair_output = native_step(limiter, 1.0, dt, pair)
        assert words(pair_output) == ("3ff2000000000000", "3ffe000000000000")
        assert exact_step(limiter, 1.0, dt, pair) == (Q(9, 8), Q(15, 8))
        assert expected_acceptance(limiter, 1.0, dt, pair, pair_output, Q(0))
        zero_output = native_step(limiter, dx, -0.0, (-0.0,))
        assert expected_acceptance(limiter, dx, -0.0, (-0.0,), zero_output, Q(0))
        flipped_zero = -zero_output[0]
        assert Q(flipped_zero) == Q(zero_output[0])
        assert not expected_acceptance(limiter, dx, -0.0, (-0.0,), (flipped_zero,), Q(0))
        print(f"{limiter}: rounded maximum error {error(observed, exact)}")

    h = 2.0**-540
    flip_state = (0.0, h, 2 * h, 0.0)
    assert h * h == 0.0 and Q(h) * Q(h) > 0
    for limiter in ("vanLeer", "vanAlbada"):
        assert exact_slope(limiter, Q(h), Q(h)) == Q(h)
        assert native_slope(limiter, h, h) == 0.0
        observed = native_step(limiter, h, 0.0625, flip_state)
        assert words(observed) == ("0000000000000000", "1e30000000000000",
                                   "1e40000000000000", "0000000000000000")
        assert exact_step(limiter, h, 0.0625, flip_state) == tuple(
            Q(h) * q for q in (Q(1, 256), Q(119, 128), Q(481, 256), Q(3, 16))
        )
        threshold = Q(h) * Q(3, 16)
        assert expected_acceptance(limiter, h, 0.0625, flip_state, observed, threshold)
        assert not expected_acceptance(limiter, h, 0.0625, flip_state, observed, threshold / 2)
        print(f"{limiter}: underflow flips the branch, maximum error (3/16) * 2^-540")

    n = 4096
    smoke = tuple(((17 * i % 31) - 15) / 16.0 for i in range(n))
    for limiter in LIMITERS:
        dx, dt = 1.0 / n, 1.0 / (8 * n)
        observed = native_step(limiter, dx, dt, smoke)
        start = perf_counter()
        assert expected_acceptance(limiter, dx, dt, smoke, observed, ROUNDED_BUDGET)
        print(f"{limiter}: {n} cells, Python oracle check {perf_counter() - start:.4f} s")


def check_propagation_examples():
    u = (1, 2, 4, 7, 0)
    v = (Q(5, 4), *u[1:])
    hu = exact_step("minmod", 1, Q(1, 64), u)
    hv = exact_step("minmod", 1, Q(1, 64), v)
    assert 6 * 7 * Q(1, 64) <= 1
    assert hu[2] == Q(3961, 1024) > hv[2] == Q(63289, 16384)
    assert sum(abs(a - b) for a, b in zip(hu, hv, strict=True)) > Q(1, 4)

    tol = Q(1, 10**6)
    for seed, cases in (
        (ROUNDED_BUDGET, ((Q(13, 4), 17), (3, 18), (4, 15),
                          (Q(25, 16), 43), (Q(3, 2), 47), (Q(7, 4), 35))),
        (Q(1, 2**70), ((4, 25), (10, 16), (6, 20), (8, 17))),
    ):
        for factor, k in cases:
            assert seed * (factor**k - 1) / (factor - 1) <= tol
            assert seed * (factor**(k + 1) - 1) / (factor - 1) > tol


if __name__ == "__main__":
    check()
    check_propagation_examples()
