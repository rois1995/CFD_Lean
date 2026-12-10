#!/usr/bin/env python3
"""Independent exact controls for the C4 periodic transport stencil."""

import json
from fractions import Fraction as Q


def step(old, source, width, velocity, diffusivity, dt):
    diffusion = dt * diffusivity / width**2
    left = diffusion + dt * max(velocity, 0) / width
    right = diffusion + dt * max(-velocity, 0) / width
    center = 1 - left - right
    return tuple(
        center * value + left * old[i - 1] + right * old[(i + 1) % len(old)] + dt * rate
        for i, (value, rate) in enumerate(zip(old, source, strict=True))
    )


def main():
    width, velocity, diffusivity, dt = Q(1, 2), Q(1, 2), Q(1, 8), Q(1, 2)
    impulse, zero = (1, 0, 0), (0, 0, 0)
    source = (Q(1, 2), Q(-1, 4), 0)
    cases = {
        "joint_endpoint": (impulse, zero, velocity, diffusivity, dt, (0, Q(3, 4), Q(1, 4))),
        "reversed_velocity": (impulse, zero, -velocity, diffusivity, dt, (0, Q(1, 4), Q(3, 4))),
        "source": (impulse, source, velocity, diffusivity, dt, (Q(1, 4), Q(5, 8), Q(1, 4))),
        "separate_cfl_passes": (
            impulse, zero, velocity, diffusivity, Q(3, 4), (Q(-1, 2), Q(9, 8), Q(3, 8))),
        "pure_convection": (impulse, zero, velocity, 0, dt, (Q(1, 2), Q(1, 2), 0)),
        "pure_diffusion": (impulse, zero, 0, diffusivity, dt, (Q(1, 2), Q(1, 4), Q(1, 4))),
        "singleton": ((2,), (Q(1, 2),), velocity, diffusivity, dt, (Q(9, 4),)),
        "two_cells": ((1, 0), (0, 0), velocity, diffusivity, dt, (0, 1)),
        "zero_timestep": (impulse, source, velocity, diffusivity, Q(0), impulse),
    }
    observations = {}
    for name, (old, rates, speed, nu, timestep, expected) in cases.items():
        updated = step(old, rates, width, speed, nu, timestep)
        amount = width * sum(updated)
        if updated != expected or amount != width * (sum(old) + timestep * sum(rates)):
            raise ValueError(f"{name}: wrong stencil or source balance")
        observations[name] = {"state": list(map(str, updated)), "amount": str(amount)}
    print(json.dumps(observations, indent=2))


if __name__ == "__main__":
    main()
