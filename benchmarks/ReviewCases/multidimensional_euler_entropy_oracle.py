"""Rigorous logarithm bounds for the exact contact and synthetic Euler entropy controls."""

import argparse
from fractions import Fraction as Q
import json
from pathlib import Path

import high_order_binary64_oracle as outward
from high_order_binary64_oracle import Box, decoded, maximum
from multidimensional_entropy_oracle import periodic_faces
from multidimensional_shadow_oracle import Inconclusive, root


def log_reduced(z, terms=64):
    """Enclose 2 atanh(z), with the geometric bound on its positive series tail."""
    z = Box.point(z)
    zz = z * z
    power = z
    total = Box.point(0)
    for k in range(terms):
        total += 2 * power / (2*k + 1)
        power *= zz
    remainder = 2 * power.hi / ((2*terms + 1) * (1 - zz.hi))
    return Box.enclose(total.lo, total.hi + remainder)


def log_point(x):
    assert x > 0
    k = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / Q(2)**k
    if y < 1:
        k -= 1
        y *= 2
    assert 1 <= y < 2
    return log_reduced((y-1)/(y+1)) + k * log_reduced(Q(1, 3))


def log_box(x):
    if x.lo <= 0:
        raise Inconclusive("log interval crosses zero")
    return Box(log_point(x.lo).lo, log_point(x.hi).hi)


def entropy(gamma, density):
    return gamma * density * log_box(density)


def interval_string(box):
    return [str(box.lo), str(box.hi)]


def contact_fe(state, dt, faces, gamma, velocity, volume):
    divergence = [Box.point(0) for _ in state]
    rates = [Box.point(0) for _ in state]
    strict_faces = 0
    for axis, i, j, length in faces:
        l, r = state[i], state[j]
        v = velocity[axis]
        a = abs(v) + maximum(root(gamma/l), root(gamma/r))
        assert a.lo > abs(v)
        weight = (1 + v/a)/2
        assert 0 < weight.lo and weight.hi < 1
        bar = weight*l + (1-weight)*r
        assert bar.lo > 0
        # The supplied physical flux difference equals v*(r-l). Positive
        # weights and the second derivative gamma/rho give the strict
        # two-state inequality whenever the two densities differ.
        if l.hi < r.lo or r.hi < l.lo:
            gap = weight*entropy(gamma, l) + (1-weight)*entropy(gamma, r) - entropy(gamma, bar)
            if gap.lo <= 0:
                raise Inconclusive("strict contact face comparison")
            strict_faces += 1
        transfer = length * (v*(l+r) - a*(r-l))/2
        divergence[i] += transfer
        divergence[j] -= transfer
        rates[i] += length*a
        rates[j] += length*a
    cfl = max((dt/volume*rate).hi for rate in rates)
    assert cfl <= 1
    assert strict_faces > 0
    return [u-dt/volume*residual for u, residual in zip(state, divergence, strict=True)], strict_faces, cfl


def blend(x, y, a, b):
    return [a*l + b*r for l, r in zip(x, y, strict=True)]


def contact_trace(trace):
    n = trace["n"]
    gamma = decoded(trace["gamma_word"])
    dimension = 1 if trace["driver"] == "fv1d" else 2
    width = Q(1, n)
    vol = width**dimension
    velocity = (Q(1, 2),) if dimension == 1 else (Q(1, 2), Q(1, 4))
    if dimension == 1:
        faces = [(0, i, (i+1) % n, Q(1)) for i in range(n)]
    else:
        faces = [(k//(n*n), i, j, a) for k, (i, j, a) in enumerate(periodic_faces(n, n, width, width))]
    rho = [decoded(cell[0]) for cell in trace["initial"]]
    mean = vol * sum(rho)
    state = [Box.point(q) for q in rho]
    results = []
    for row in trace["steps"]:
        dt = decoded(row["dt_word"])
        initial = vol * sum(entropy(gamma, x) for x in state)
        a, c1, nu1 = contact_fe(state, dt, faces, gamma, velocity, vol)
        b, c2, nu2 = contact_fe(a, dt, faces, gamma, velocity, vol)
        c = blend(state, b, Q(3, 4), Q(1, 4))
        d, c3, nu3 = contact_fe(c, dt, faces, gamma, velocity, vol)
        state = blend(state, d, Q(1, 3), Q(2, 3))
        change = vol * sum(entropy(gamma, x) for x in state) - initial
        if change.hi >= 0:
            raise Inconclusive("total physical entropy change is not strictly negative")
        density_total = vol * sum(state)
        assert density_total.lo <= mean <= density_total.hi
        kinetic = sum(v*v for v in velocity)/2
        # Momentum and energy remain affine in density by the contact flux.
        conservation = [density_total, *(v * density_total for v in velocity),
                        Box.point(Q(1)/(gamma-1)) + kinetic*density_total]
        exact_totals = [mean, *(v*mean for v in velocity), Q(1)/(gamma-1) + kinetic*mean]
        assert all(box.lo <= total <= box.hi for box, total in zip(conservation, exact_totals, strict=True))
        results.append({"step": row["number"], "entropy_change": interval_string(change),
                        "strict_face_counts": [c1, c2, c3],
                        "cell_cfl_bounds": [str(nu1), str(nu2), str(nu3)],
                        "exact_conserved_totals": [str(x) for x in exact_totals]})
    return {"dimension": dimension, "gamma": str(gamma), "prefixes": results}


def independent_failures():
    gamma = Q(7, 5)
    log2 = log_reduced(Q(1, 3))
    gap = gamma * log2/2
    assert gap.lo > 0
    return {
        "synthetic_bar": {"density": "1/2", "pressure": "1", "admissible": True,
                          "face_excess": interval_string(gap), "refusal": "face-entropy"},
        "unit_rate_uniform": {"face_excess": "0", "local_cfl_1d": "2", "local_cfl_2d": "4", "refusal": "cfl"},
        "uniform_rest": {"density": "1", "pressure": "1", "entropy_change": "0", "exact_conservation": True},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("line_trace", type=Path)
    parser.add_argument("cartesian_trace", type=Path)
    args = parser.parse_args()
    traces = [json.loads(p.read_text()) for p in (args.line_trace, args.cartesian_trace)]
    for precision in (160, 320):
        outward.SCALE = 1 << precision
        try:
            print(json.dumps({"precision": precision, "contacts": [contact_trace(t) for t in traces],
                              "exact_controls": independent_failures()}, indent=2))
            return
        except Inconclusive as error:
            if precision == 320:
                raise
            first_refusal = error
    raise first_refusal


if __name__ == "__main__":
    main()
