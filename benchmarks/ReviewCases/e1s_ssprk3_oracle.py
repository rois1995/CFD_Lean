"""Independent E1S proposal fixture, using Fraction and ordered binary64 operations."""

from fractions import Fraction as Q
from struct import pack

from e1p_propagation_oracle import local_error, step


def words(state):
    return tuple(pack(">d", value).hex() for value in state)


def mix(a, left, b, right):
    return [a * x + b * y for x, y in zip(left, right, strict=True)]


def mix_error(a, left, b, right, actual):
    exact = mix(Q(a), list(map(Q, left)), Q(b), list(map(Q, right)))
    return max(abs(Q(x) - y) for x, y in zip(actual, exact, strict=True))


def ssprk_stages(dx, dt, state, coefficients):
    three_quarters, quarter, third, two_thirds = coefficients
    first = step(dx, dt, state)
    second = step(dx, dt, first)
    blend = mix(three_quarters, state, quarter, second)
    third_euler = step(dx, dt, blend)
    output = mix(third, state, two_thirds, third_euler)
    return first, second, blend, third_euler, output


def weighted_distance(dx, left, right):
    return dx * sum(abs(Q(x) - Q(y)) for x, y in zip(left, right, strict=True))


def check():
    dx, radius = Q(3), Q(2)
    machine = [1.0, 2.0, 0.0]
    exact = list(map(Q, machine))
    real_coefficients = (Q(3, 4), Q(1, 4), Q(1, 3), Q(2, 3))
    machine_coefficients = (0.75, 0.25, 1.0 / 3.0, 2.0 / 3.0)
    assert words(machine_coefficients) == (
        "3fe8000000000000", "3fd0000000000000", "3fd5555555555555", "3fe5555555555555",
    )
    coefficient_errors = tuple(Q(m) - r for m, r in zip(
        machine_coefficients, real_coefficients, strict=True))
    assert coefficient_errors == (0, 0, -Q(1, 3 * 2**54), -Q(1, 3 * 2**53))
    coefficient_budget = radius * sum(map(abs, coefficient_errors))
    assert coefficient_budget == radius * Q(1, 2**54)
    stage_budget = Q(1, 2**52)
    per_step_budget = Q(2, 3) * (2 * stage_budget / 4 + 2 * stage_budget)
    per_step_budget += stage_budget + coefficient_budget
    expected_stages = (
        (
            ("3feeaaaaaaaaaaab", "3ffc555555555555", "3fd1555555555555"),
            ("3fedaa38e38e38e4", "3ff9e28e38e38e39", "3fdd215555555555"),
            ("3fef6a8e38e38e39", "3ffe78a38e38e38e", "3fbd215555555555"),
            ("3fee36b50e699cf9", "3ffb57de579d4ce8", "3fd6331c84b7926f"),
            ("3feecf235ef11350", "3ffce53ee513889a", "3fcd997b5b9f6de9"),
        ),
        (
            ("3fee4910fd65f030", "3ffb95e4853df10f", "3fd5164bf03c5b60"),
            ("3fedd5db13ae5d75", "3ffa77e2982c68b1", "3fda74bf77f1a24d"),
            ("3fee90d14c2065d9", "3ffc49e7d1d9c0a0", "3fd1b6be205831cb"),
            ("3fee134afc1ccd96", "3ffb11eef8e9fbf1", "3fd791ae241e750e"),
            ("3fee51e872638f7e", "3ffbadb447a28028", "3fd4a55dfcaee05a"),
        ),
    )
    prefix_bound = Q(0)
    cell_count = len(machine)

    for k, dt in enumerate((Q(1, 4), Q(1, 8)), 1):
        assert 4 * radius * dt <= dx
        stages = ssprk_stages(float(dx), float(dt), machine, machine_coefficients)
        stage_words = tuple(map(words, stages))
        assert stage_words == expected_stages[k - 1]
        first, second, blend, third_euler, output = stages
        local_exact = ssprk_stages(dx, dt, list(map(Q, machine)), real_coefficients)
        exact_stages = ssprk_stages(dx, dt, exact, real_coefficients)
        assert all(len(stage) == cell_count and all(abs(Q(u)) <= radius for u in stage)
                   for stage in (machine, exact, *stages, *local_exact, *exact_stages))
        three_quarters, quarter, third, two_thirds = machine_coefficients
        local_errors = (
            local_error(dx, dt, machine, first),
            local_error(dx, dt, first, second),
            mix_error(three_quarters, machine, quarter, second, blend),
            local_error(dx, dt, blend, third_euler),
            mix_error(third, machine, two_thirds, third_euler, output),
        )
        assert all(error <= stage_budget for error in local_errors)
        assert any(error > 0 for error in local_errors)
        assert weighted_distance(dx, output, local_exact[-1]) <= cell_count * dx * per_step_budget

        prefix_bound += cell_count * dx * per_step_budget
        assert prefix_bound == k * Q(57, 2**53)
        exact = exact_stages[-1]
        error = weighted_distance(dx, output, exact)
        assert error <= prefix_bound
        assert all(abs(Q(u) - v) <= prefix_bound / dx for u, v in zip(output, exact, strict=True))
        print(f"prefix={k} dt_word={words([float(dt)])[0]} weighted_l1={float(error):.17g} "
              f"weighted_l1_bound={prefix_bound} stage_words={stage_words}")
        machine = output


if __name__ == "__main__":
    check()
