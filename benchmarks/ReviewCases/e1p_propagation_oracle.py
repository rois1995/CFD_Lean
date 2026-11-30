"""Independent proposal controls for E1P, using Fraction and operation-ordered binary64."""

from fractions import Fraction as Q
from struct import pack
from time import perf_counter


def flux(left, right):
    mean = (left * left / 2 + right * right / 2) / 2
    return mean - max(abs(left), abs(right)) / 2 * (right - left)


def step(dx, dt, state):
    faces = [flux(a, b) for a, b in zip(state, state[1:] + state[:1], strict=True)]
    return [u + dt * (-(faces[i] - faces[i - 1]) / dx) for i, u in enumerate(state)]


def local_error(dx, dt, state, successor):
    exact = step(Q(dx), Q(dt), list(map(Q, state)))
    return max(abs(Q(actual) - ref) for actual, ref in zip(successor, exact, strict=True))


def short_replay(dt, budget, bound_label):
    dx = 3
    machine = [1.0, 2.0, 0.0]
    exact = list(map(Q, machine))
    rows = []
    for k in range(1, 4):
        successor = step(float(dx), float(dt), machine)
        error = local_error(dx, dt, machine, successor)
        exact = step(Q(dx), dt, exact)
        assert all(abs(u) <= 2 for u in successor + exact)
        accumulated = dx * sum(abs(Q(u) - v) for u, v in zip(successor, exact, strict=True))
        assert error <= budget
        rows.append((tuple(pack(">d", q).hex() for q in successor), accumulated))
        print(f"dt={dt} prefix={k} local_max={error} weighted_l1={accumulated} {bound_label}={k * 9 * budget}")
        machine = successor
    return rows


def check():
    budget = Q(1, 2**52)
    original = short_replay(Q(1), budget, "out_of_cfl_cross_check")
    assert tuple(words for words, _ in original) == (
        ("3feaaaaaaaaaaaab", "3ff1555555555556", "3ff1555555555555"),
        ("3fed8e38e38e38e4", "3feff1c71c71c71d", "3ff1400000000000"),
        ("3fef489e06522c3f", "3fef2e70329161fa", "3ff0c478e38e38e4"),
    )
    assert [error for _, error in original] == [
        Q(7, 9007199254740992), Q(3, 9007199254740992), Q(115, 243194379878006784),
    ]
    assert all(error <= k * 9 * budget for k, (_, error) in enumerate(original, 1))
    assert 4 * 2 * 1 > 3
    low, high = [Q(-1), Q(3, 2), Q(-1)], [Q(-1), Q(2), Q(-1)]
    assert all(a <= b for a, b in zip(low, high, strict=True))
    assert step(Q(3), Q(1), low)[1] == Q(1, 4)
    assert step(Q(3), Q(1), high)[1] == 0

    dt = Q(1, 4)
    assert 4 * 2 * dt <= 3
    companion = short_replay(dt, budget, "weighted_l1_budget_bound")
    assert tuple(words for words, _ in companion) == (
        ("3feeaaaaaaaaaaab", "3ffc555555555555", "3fd1555555555555"),
        ("3fedaa38e38e38e4", "3ff9e28e38e38e39", "3fdd215555555555"),
        ("3fecf709ca28086e", "3ff81a7740f14044", "3fe2d407b3f5770c"),
    )
    for k, (_, error) in enumerate(companion, 1):
        assert error <= k * 9 * budget
    state = [1.0, 2.0, 0.0]
    assert local_error(3, dt, state, step(3.0, float(dt), state)) > 0
    assert 4 * 2 * Q(3, 8) == 3
    assert local_error(3, Q(3, 8), state, step(3.0, 3.0 / 8.0, state)) == 0

    dx, dt = Q(1, 64), Q(1, 256)
    assert 4 * dt == dx
    state = [(i % 16 - 8) / 16 for i in range(64)]
    start = perf_counter()
    max_error = Q(0)
    for _ in range(256):
        successor = step(float(dx), float(dt), state)
        assert all(abs(u) <= 1 for u in successor)
        max_error = max(max_error, local_error(dx, dt, state, successor))
        state = successor
    assert max_error <= Q(1, 2**48)
    print(f"64 cells × 256 steps: max_local_error={max_error} "
          f"weighted_l1_budget={64 * dx * 256 * Q(1, 2**48)} oracle_seconds={perf_counter() - start:.3f}")


if __name__ == "__main__":
    check()
