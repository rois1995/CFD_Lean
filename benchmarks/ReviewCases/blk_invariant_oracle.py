#!/usr/bin/env python3
"""Recompute the seven BLK acceptance fixtures with independent rational arithmetic."""

import json
from fractions import Fraction as Q
from math import isqrt


def triangle(dt, reversed_area=False):
    states = (Q(1), Q(1)) if reversed_area else (Q(2), Q(5))
    volumes = (1, 2)
    faces = [
        (0, 1, (-1, 2)),
        (0, None, (0, -2)),
        (0, None, (-1 if reversed_area else 1, 0)),
        (1, None, (1, 2)),
        (1, None, (-2, 0)),
    ]
    residuals = [Q(0), Q(0)]
    rates = [0, 0]
    closure = [[0, 0], [0, 0]]
    for owner, neighbor, area in faces:
        speed = area[0] + 2 * area[1]
        right = Q(1) if neighbor is None else states[neighbor]
        transfer = speed * (states[owner] if speed >= 0 else right)
        contributions = [(owner, 1)] if neighbor is None else [(owner, 1), (neighbor, -1)]
        for cell, sign in contributions:
            residuals[cell] += sign * transfer
            rates[cell] += abs(speed)
            for axis, component in enumerate(area):
                closure[cell][axis] += sign * component
    result = [u - dt * residual / volume for u, residual, volume in zip(states, residuals, volumes)]
    cfl = [dt * rate <= volume for rate, volume in zip(rates, volumes)]
    return result, rates, cfl, closure


def burgers(u):
    return u**2 / 2


def hll_formula(left, right, sl, sr):
    return (sr * burgers(left) - sl * burgers(right) + sl * sr * (right - left)) / (sr - sl)


def euler_flux_and_rate(state, area):
    density, mx, my, energy = state
    pressure = energy - (mx**2 + my**2) / (2 * density)  # gamma = 2
    normal_momentum = mx * area[0] + my * area[1]
    normal_velocity = normal_momentum / density
    sound_squared = 2 * pressure / density
    area_squared = area[0] ** 2 + area[1] ** 2
    sound = Q(isqrt(sound_squared.numerator), isqrt(sound_squared.denominator))
    length = isqrt(area_squared)
    if sound**2 != sound_squared or length**2 != area_squared:
        raise ValueError("Euler fixture needs rational sound speed and integer area norm")
    return (
        (normal_momentum, mx * normal_velocity + pressure * area[0],
         my * normal_velocity + pressure * area[1], (energy + pressure) * normal_velocity),
        abs(normal_velocity) + sound * length,
    )


def euler_split_control():
    def rusanov(left, right, area):
        f_left, speed_left = euler_flux_and_rate(left, area)
        f_right, speed_right = euler_flux_and_rate(right, area)
        speed = max(speed_left, speed_right)
        flux = [(f + g - speed * (r - l)) / 2 for f, g, l, r in zip(f_left, f_right, left, right)]
        return flux, speed

    left = tuple(map(Q, (1, 0, 0, 2)))
    right = tuple(map(Q, (4, 0, 0, 2)))
    inner, inner_rate = rusanov(left, right, (1, 0))
    outer_left, left_rate = rusanov(left, left, (-1, 0))
    outer_right, right_rate = rusanov(right, right, (1, 0))
    dt = Q(3, 8)
    next_left = [u - dt * (f + b) for u, f, b in zip(left, inner, outer_left)]
    next_right = [u - dt * (-f + b) for u, f, b in zip(right, inner, outer_right)]
    bar = [dt * (inner_rate + rate) for rate in (left_rate, right_rate)]
    return next_left, next_right, [c / 2 for c in bar], bar


def repeated_faces(dt):
    areas = [1] * 3 + [-1] * 3
    rate = sum(abs(a) for a in areas)
    result = 1 - dt * sum(a * (1 if a > 0 else 0) for a in areas)
    return result, rate, dt * rate <= 1


def main():
    feasible = triangle(Q(1, 8))
    unsafe = triangle(Q(1, 2))
    reversed_normal = triangle(Q(1, 8), reversed_area=True)
    before, fe = Q(1), Q(0)
    bad_blend = -before / 4 + 5 * fe / 4
    periodic = [Q(2), Q(2), Q(1)]
    invalid_fluxes = [hll_formula(u, periodic[(i + 1) % len(periodic)], 1, 2)
                      for i, u in enumerate(periodic)]
    invalid_hll = periodic[1] - (invalid_fluxes[1] - invalid_fluxes[0]) / 8
    left, right = Q(1), Q(2)
    hll = hll_formula(left, right, min(0, left, right), max(0, left, right))
    rusanov = (burgers(left) + burgers(right) - max(abs(left), abs(right)) * (right - left)) / 2
    observed = {
        "a": (feasible, unsafe),
        "b": reversed_normal,
        "c": (fe, bad_blend),
        "d": invalid_hll,
        "e": euler_split_control(),
        "f": (Q(1, 2) * 2 <= 1, repeated_faces(Q(1, 2)), repeated_faces(Q(1, 6))),
        "g": (hll, rusanov),
    }
    expected = {
        "a": (([Q(3, 2), Q(63, 16)], [8, 10], [True, True], [[0, 0], [0, 0]]),
              ([0, Q(3, 4)], [8, 10], [False, False], [[0, 0], [0, 0]])),
        "b": ([Q(5, 4), 1], [8, 10], [True, True], [[-2, 0], [0, 0]]),
        "c": (0, Q(-1, 4)),
        "d": Q(33, 16),
        "e": ([Q(17, 8), 0, 0, 2], [Q(23, 8), 0, 0, 2], [Q(3, 4), Q(9, 16)], [Q(3, 2), Q(9, 8)]),
        "f": (True, (Q(-1, 2), 6, False), (Q(1, 2), 6, True)),
        "g": (Q(1, 2), Q(1, 4)),
    }
    for control, value in observed.items():
        if value != expected[control]:
            raise ValueError(f"BLK control {control}: {value!r} != {expected[control]!r}")
    print(json.dumps(observed, default=str, sort_keys=True))


if __name__ == "__main__":
    main()
