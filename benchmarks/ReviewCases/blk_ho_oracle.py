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


def weno_edge(stencil, epsilon):
    a, b, c, d, e = stencil
    values = ((2*a - 7*b + 11*c) / 6, (-b + 5*c + 2*d) / 6, (2*c + 5*d - e) / 6)
    indicators = (
        Q(13, 12)*(a - 2*b + c)**2 + (a - 4*b + 3*c)**2 / 4,
        Q(13, 12)*(b - 2*c + d)**2 + (b - d)**2 / 4,
        Q(13, 12)*(c - 2*d + e)**2 + (3*c - 4*d + e)**2 / 4,
    )
    weights = [d / (epsilon + beta)**2 for d, beta in zip((Q(1, 10), Q(3, 5), Q(3, 10)), indicators, strict=True)]
    return sum(w*v for w, v in zip(weights, values, strict=True)) / sum(weights)


def burgers_weno_control():
    means = tuple(map(Q, (0, 0, 0, 0, 1, 1, 1, 1)))
    eps = Q(1, 100)

    def evaluate(cell):
        mean = means[cell]
        stencil = [means[(cell + i) % len(means)] for i in (-2, -1, 0, 1, 2)]
        left, right = weno_edge(stencil[::-1], eps), weno_edge(stencil, eps)
        points = (left, (6*mean - left - right) / 4, right)
        low, high = min(points), max(points)
        theta = min(Q(1), (1-mean) / (high-mean) if high > 1 else Q(1),
                    mean / (mean-low) if low < 0 else Q(1))
        return points, theta, tuple(mean + theta*(value-mean) for value in points)

    def rusanov(l, r):
        return (l*l+r*r)/4 - max(abs(l), abs(r))*(r-l)/2

    points, theta, scaled = evaluate(2)
    left = rusanov(evaluate(1)[2][-1], scaled[0])
    right = rusanov(scaled[-1], evaluate(3)[2][0])
    updated = means[2] - Q(1, 16)*(right-left)
    assert points[-1] == -Q(9, 2273780)
    assert sum(w*v for w, v in zip((Q(1, 6), Q(2, 3), Q(1, 6)), points, strict=True)) == means[2]
    assert theta == 0 and scaled == (0, 0, 0) and left == right == updated == 0
    return {"raw_samples": list(map(str, points)), "factor": str(theta), "scaled_samples": list(map(str, scaled)),
            "left_transfer": str(left), "right_transfer": str(right), "updated_mean": str(updated)}


if __name__ == "__main__":
    print(json.dumps({**local_controls(), "burgers_weno": burgers_weno_control()}, sort_keys=True))
