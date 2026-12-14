"""Exact-rational invariant-domain controls for reconstructed finite-volume updates."""

import json
from fractions import Fraction


Q = Fraction


def upwind(left, right, area):
    return area * (left if area >= 0 else right)


def update(mean, dt, exterior):
    return mean - dt * sum(upwind(left, right, area) for left, right, area in exterior)


def pressure(density, momentum, energy):
    return energy - momentum**2 / (2 * density)


def local_controls():
    weights = (Q(1, 6), Q(2, 3), Q(1, 6))
    samples = (Q(0), Q(0), Q(1))
    mean = sum(w * sample for w, sample in zip(weights, samples, strict=True))
    dt = Q(3, 8)
    boundary = [(samples[0], Q(0), Q(-1)), (samples[-1], Q(0), Q(1))]
    actual = update(mean, dt, boundary)
    assert dt * 2 <= 1 and dt * 2 > weights[-1] and actual == -Q(5, 24)

    trace = (Q(-1, 4), Q(5, 4))
    assert sum(trace) / 2 == Q(1, 2) and not 0 <= trace[0] <= 1
    assert pressure(Q(1), Q(1), Q(1)) == Q(1, 2) and pressure(Q(1), Q(2), Q(1)) == -1

    repeated = 3 * boundary
    local_rate = sum(abs(area) for _, _, area in repeated)
    unguarded = update(Q(1, 2), Q(1, 4), repeated)
    guarded = update(Q(1, 2), Q(1, 12), repeated)
    assert Q(1, 4) * 2 <= Q(1, 2) < Q(1, 4) * local_rate
    assert Q(1, 12) * local_rate <= Q(1, 2)
    assert unguarded == -Q(1, 4) and guarded == Q(1, 4)
    return {
        "weighted_cfl": {"mean": str(mean), "updated": str(actual), "boundary_weight": str(weights[-1])},
        "invalid_traces": {"scalar": list(map(str, trace)), "euler_pressure": "-1"},
        "repeated_faces": {"rate": str(local_rate), "unguarded": str(unguarded), "guarded": str(guarded)},
    }


if __name__ == "__main__":
    print(json.dumps(local_controls(), sort_keys=True))
