"""Independent outward reference for the nine periodic MD64 finite-volume paths."""

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import floor, isqrt
from pathlib import Path

import high_order_binary64_oracle as outward
from high_order_binary64_oracle import Box, decoded, maximum, positive, weno_uniform

from multidimensional_entropy_oracle import periodic_faces


class Inconclusive(ValueError):
    """The working interval cannot decide the requested comparison."""


def root(box):
    if box.lo < 0:
        raise Inconclusive("square root enclosure crosses zero")
    scale = outward.SCALE
    lo = Q(isqrt(floor(box.lo * scale**2)), scale)
    hi = Q(isqrt(floor(box.hi * scale**2)), scale)
    return Box(lo, hi if hi**2 == box.hi else hi + Q(1, scale))


def absolute(box):
    return Box(max(0, box.lo, -box.hi), max(abs(box.lo), abs(box.hi)))


def nearby(cell, axis, offset, n, dimension):
    if dimension == 1:
        return (cell + offset) % n
    y, x = divmod(cell, n)
    return y * n + (x + offset) % n if axis == 0 else ((y + offset) % n) * n + x


def stencil(states, cell, axis, orientation, n, dimension):
    return [states[nearby(cell, axis, offset * orientation, n, dimension)] for offset in range(-2, 3)]


def combine(q, r, a, b):
    return tuple(a * x + b * y for x, y in zip(q, r, strict=True))


def blend(left, right, a, b):
    return [combine(q, r, a, b) for q, r in zip(left, right, strict=True)]


def moment(k, x):
    return ((Q(x) + Q(1, 2))**(k+1) - (Q(x) - Q(1, 2))**(k+1)) / (k+1)


@lru_cache(maxsize=None)
def inverse_moments(offsets):
    """Recover a polynomial independently from its prescribed cell averages."""
    size = len(offsets)
    m = [[moment(j, x) for j in range(size)] + [Q(i == j) for j in range(size)]
         for i, x in enumerate(offsets)]
    for j in range(size):
        pivot = next(i for i in range(j, size) if m[i][j])
        m[j], m[pivot] = m[pivot], m[j]
        diagonal = m[j][j]
        m[j] = [v / diagonal for v in m[j]]
        for k in range(size):
            if k != j:
                multiple = m[k][j]
                m[k] = [x - multiple * y for x, y in zip(m[k], m[j], strict=True)]
    return [row[size:] for row in m]


def cross_fit(values, offsets):
    inverse = inverse_moments(offsets)
    unit = [values[i + 2] - values[2] for i in offsets]
    return tuple(sum(coefficient * value for coefficient, value in zip(inverse[k], unit, strict=True)
                     if coefficient) if k < len(offsets) else Box.point(0)
                 for k in range(1, 5))


@lru_cache(maxsize=None)
def derivative_gram():
    """Integrate products of monomial derivatives over the central unit cell."""
    return [[sum(
        Q(falling(i, d) * falling(j, d)) * moment(i + j - 2*d, 0)
        for d in range(1, min(i, j)+1))
        for j in range(1, 5)] for i in range(1, 5)]


def falling(n, d):
    result = 1
    for k in range(d):
        result *= n - k
    return result


def transverse(values, epsilon, nodes):
    ideal = cross_fit(values, (-2, -1, 0, 1, 2))
    side = [cross_fit(values, offsets) for offsets in ((-2, -1, 0), (-1, 0, 1), (0, 1, 2))]
    central = [2 * value - sum(row[k] for row in side)/3 for k, value in enumerate(ideal)]
    polys = [central, *side]
    gram = derivative_gram()
    indicators = [sum(gram[i][j] * poly[i] * poly[j] for i in range(4) for j in range(4) if gram[i][j])
                  for poly in polys]
    inverse = [weight / ((epsilon + indicator) * (epsilon + indicator))
               for weight, indicator in zip((3, 1, 1, 1), indicators, strict=True)]
    total = sum(inverse)
    coefficients = [sum(w * poly[k] for w, poly in zip(inverse, polys, strict=True)) / total for k in range(4)]
    result = []
    for node in nodes:
        basis = [node, node * node - Q(1, 12), node * node * node,
                 (node * node) * (node * node) - Q(1, 80)]
        result.append(values[2] + sum(c * x for c, x in zip(coefficients, basis, strict=True)))
    return result


@dataclass(frozen=True)
class Profile:
    n: int
    dimension: int
    euler: bool
    method: str
    gamma: Q
    epsilon: Q

    @property
    def width(self):
        return Q(1, self.n)

    @property
    def volume(self):
        return self.width**self.dimension

    def primitive(self, state):
        rho, *momenta, energy = state
        pressure = (self.gamma - 1) * (energy - sum(m * m for m in momenta) / (2 * rho))
        return rho, momenta, energy, pressure

    def admissible(self, state):
        return not self.euler or (positive(state[0]) and positive(self.primitive(state)[-1]))

    def check_margin(self, state):
        if self.euler:
            rho, _, _, pressure = self.primitive(state)
            if min(rho.lo, pressure.lo) < Q(1, 2**24):
                raise Inconclusive("Euler selected state lacks the frozen margin")

    def flux(self, state, axis):
        if not self.euler:
            u, = state
            return (u*u/2,), absolute(u)
        rho, m, energy, pressure = self.primitive(state)
        velocity = m[axis] / rho
        physical = (m[axis], *(j * velocity + (pressure if d == axis else 0) for d, j in enumerate(m)),
                    (energy + pressure) * velocity)
        return physical, absolute(velocity) + root(self.gamma * pressure / rho)


def muscl(profile, states):
    cells = []
    for i, center in enumerate(states):
        sides = []
        for axis in range(profile.dimension):
            before = states[nearby(i, axis, -1, profile.n, profile.dimension)]
            after = states[nearby(i, axis, 1, profile.n, profile.dimension)]
            increment = []
            for old, u, new in zip(before, center, after, strict=True):
                a, b = u - old, new - u
                increment.append(a * b / (a + b) if positive(a * b) else Box.point(0))
            sides.append((combine(center, increment, 1, -1), combine(center, increment, 1, 1)))
        if not all(profile.admissible(side) for pair in sides for side in pair):
            sides = [(center, center)] * profile.dimension
        cells.append(sides)
    return cells


def weno(profile, states):
    if profile.dimension == 1:
        cells = []
        for i, center in enumerate(states):
            l = stencil(states, i, 0, -1, profile.n, 1)
            r = stencil(states, i, 0, 1, profile.n, 1)
            pair = tuple(tuple(weno_uniform(column, profile.epsilon) for column in zip(*side, strict=True))
                         for side in (l, r))
            cells.append(pair if all(profile.admissible(side) for side in pair) else (center, center))
        return [[((cells[i][1], cells[(i+1) % profile.n][0], Q(1)),) for i in range(len(cells))]]
    nodes = (-root(Box.point(Q(3, 5)))/2, Box.point(0), root(Box.point(Q(3, 5)))/2)
    result = []
    for axis in range(profile.dimension):
        normal = []
        for i, state in enumerate(states):
            ahead = nearby(i, axis, 1, profile.n, profile.dimension)
            q, r = stencil(states, i, axis, 1, profile.n, profile.dimension), stencil(
                states, ahead, axis, -1, profile.n, profile.dimension)
            normal.append((tuple(weno_uniform(column, profile.epsilon) for column in zip(*q, strict=True)),
                           tuple(weno_uniform(column, profile.epsilon) for column in zip(*r, strict=True))))
        points = []
        for i in range(len(normal)):
            ahead = nearby(i, axis, 1, profile.n, 2)
            points_at_side = []
            for side, owner in enumerate((i, ahead)):
                stencil_at_side = [normal[nearby(i, 1-axis, j, profile.n, 2)][side] for j in range(-2, 3)]
                values = list(zip(*(transverse(column, profile.epsilon, nodes)
                                    for column in zip(*stencil_at_side, strict=True)), strict=True))
                points_at_side.append(values if all(profile.admissible(u) for u in values) else [states[owner]] * 3)
            points.append(tuple(zip(*points_at_side, (Q(5, 18), Q(4, 9), Q(5, 18)), strict=True)))
        result.append(points)
    return result


def spatial(profile, u, dt):
    """Visit each oriented face once and accumulate its signed transfer."""
    for q in u:
        profile.check_margin(q)
    zero = tuple(Box.point(0) for _ in u[0])
    divergence = [zero] * len(u)
    rates = [Box.point(0) for _ in u]
    max_face = Box.point(0)
    reconstructed = muscl(profile, u) if profile.method == "muscl" else None
    samples = weno(profile, u) if profile.method == "weno-js5" else None
    faces = periodic_faces(profile.n, profile.n, profile.width, profile.width) if profile.dimension == 2 else (
        (i, (i+1) % profile.n, Q(1)) for i in range(profile.n))
    for k, (i, j, area) in enumerate(faces):
        axis = k // len(u)
        if samples is not None:
            points = samples[axis][i]
        elif reconstructed is not None:
            points = ((reconstructed[i][axis][1], reconstructed[j][axis][0], Q(1)),)
        else:
            points = ((u[i], u[j], Q(1)),)
        transfer = zero
        rate = Box.point(0)
        for l, r, weight in points:
            profile.check_margin(l)
            profile.check_margin(r)
            fl, al = profile.flux(l, axis)
            fr, ar = profile.flux(r, axis)
            a = maximum(al, ar)
            numerical = tuple((x+y-a*(b-c))/2 for x, y, b, c in zip(fl, fr, r, l, strict=True))
            transfer = combine(transfer, numerical, 1, area * weight)
            rate = maximum(rate, area * a)
        divergence[i] = combine(divergence[i], transfer, 1, 1)
        divergence[j] = combine(divergence[j], transfer, 1, -1)
        max_face = maximum(max_face, rate)
        rates[i] += rate
        rates[j] += rate
    half_incident = max((dt * r / profile.volume).hi / 2 for r in rates)
    courant = ((dt * max_face / profile.width).hi if profile.dimension == 1 else half_incident)
    if max(courant, half_incident) > Q(1, 2):
        raise Inconclusive(f"CFL bound is {float(courant):.5g}")
    return blend(u, divergence, 1, -dt/profile.volume), courant


def tableau(profile, initial, dt):
    a, cfl1 = spatial(profile, initial, dt)
    b, cfl2 = spatial(profile, a, dt)
    c = blend(initial, b, Q(3, 4), Q(1, 4))
    d, cfl3 = spatial(profile, c, dt)
    e = blend(initial, d, Q(1, 3), Q(2, 3))
    return [initial, a, b, c, d, e], [cfl1, cfl2, cfl3]


def parse_word_row(row):
    return [tuple(decoded(word) for word in cell) for cell in row]


def component_moments(prof, cells):
    return [prof.volume * sum(values) for values in zip(*cells, strict=True)]


def magnitude_bounds(prof, shadow, native, claimed):
    below, upper, worst, width = Q(0), Q(0), Q(0), Q(0)
    for exact, machine in zip(shadow, native, strict=True):
        prof.check_margin(exact)
        for box, value in zip(exact, machine, strict=True):
            delta = absolute(box - value)
            below += prof.volume * delta.lo
            upper += prof.volume * delta.hi
            worst = max(worst, delta.hi)
            width = max(width, box.hi - box.lo)
    if upper > Q(1, 2**26) or worst > Q(1, 2**22) or width > Q(1, 2**24):
        raise Inconclusive("discrete budgets are not established")
    if claimed and below > Q(claimed["weighted_l1_upper_bound"]):
        raise AssertionError("independent lower error contradicts the Lean certificate")
    return [str(upper), str(worst), str(width)]


def profile_from(trace):
    model = trace["model"]
    return Profile(trace["n"], 1 if trace["driver"] == "fv1d" else 2, model == "euler", trace["reconstruction"],
                   decoded(trace["gamma_word"]) if model == "euler" else Q(0),
                   decoded(trace["weno_epsilon_word"]) if trace["reconstruction"] == "weno-js5" else Q(0))


def compare(trace, certificate, precision):
    saved_scale = outward.SCALE
    outward.SCALE = 1 << precision
    try:
        prof = profile_from(trace)
        first = parse_word_row(trace["initial"])
        totals = component_moments(prof, first)
        shadow = [tuple(Box.point(x) for x in cell) for cell in first]
        reports = []
        for i, row in enumerate(trace["steps"]):
            dt = decoded(row["dt_word"])
            slots, cfl = tableau(prof, shadow, dt)
            observed = [parse_word_row(slot) for slot in row["slots"]]
            claimed = certificate["prefixes"][i]["slots"] if certificate else [None] * 6
            bounds = [magnitude_bounds(prof, exact, machine, bound)
                      for exact, machine, bound in zip(slots, observed, claimed, strict=True)]
            shadow = slots[-1]
            for box, initial in zip(component_moments(prof, shadow), totals, strict=True):
                assert box.lo <= initial <= box.hi, "conservative reference lost an initial moment"
            defects = [str(x - y) for x, y in zip(component_moments(prof, observed[-1]), totals, strict=True)]
            if i == 0 and prof.method != "first-order":
                first_order = Profile(prof.n, prof.dimension, prof.euler, "first-order", prof.gamma, prof.epsilon)
                base = [tuple(Box.point(x) for x in cell) for cell in first]
                ordinary, _ = spatial(first_order, base, dt)
                assert any(a.hi < b.lo or b.hi < a.lo for l, r in zip(ordinary, slots[1], strict=True)
                           for a, b in zip(l, r, strict=True)), "high-order action equals first order"
            reports.append({"number": i+1, "slot_bounds": bounds, "stage_cfl_bounds": [str(x) for x in cfl],
                            "signed_native_component_defects": defects})
        return reports
    finally:
        outward.SCALE = saved_scale


def qualify(trace, certificate=None):
    levels = (1024, 2048) if trace["reconstruction"] == "weno-js5" else (160, 320)
    refusal = None
    for precision in levels:
        try:
            return {"precision": precision, "first_refusal": refusal, "prefixes": compare(trace, certificate, precision)}
        except (Inconclusive, AssertionError) as err:
            if isinstance(err, AssertionError) and not str(err).startswith(("oracle divisor contains zero",
                                                                           "oracle cannot determine limiter sign")):
                raise
            refusal = str(err)
    raise Inconclusive(refusal)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trace", type=Path)
    parser.add_argument("certificate", type=Path, nargs="?")
    args = parser.parse_args()
    trace = json.loads(args.trace.read_text())
    certificate = json.loads(args.certificate.read_text()) if args.certificate else None
    print(json.dumps(qualify(trace, certificate), indent=2))


if __name__ == "__main__":
    main()
