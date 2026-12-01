"""Exact controls for FV1D-U. Run with python3 and no installed packages.

The accepted FVT and E-T controls use rational states and test trace selection
before evaluating a flux. Replay their minmod case the same way. For physical
Rusanov steps, check that each sound-speed radicand has square numerator and
denominator. The evolving alternating-contact fixture is chosen to satisfy
this at every flux evaluation. A separate smooth-data sweep and fallback
stress case prescribe a rational dissipation speed to exercise nonzero
slopes and paired fallback independently of the physical speed law.
"""

from fractions import Fraction as Q
from math import isqrt
import sys


LIMITERS = ("none", "minmod", "mc", "superbee", "vanleer", "vanalbada")
METHODS = ("first", *LIMITERS)
EPSILON = Q(1)
TWO = Q(2)
HALF = Q(1, 2)


def state(*components):
    return tuple(map(Q, components))


def add_scaled(a, x, b, y):
    return tuple(a * u + b * v for u, v in zip(x, y, strict=True))


def blend(a, x, b, y):
    return tuple(add_scaled(a, u, b, v) for u, v in zip(x, y, strict=True))


def pressure(q, gamma):
    rho, momentum, energy = q
    return (gamma - 1) * (energy - momentum**2 / (2 * rho))


def admissible(q, gamma):
    return q[0] > 0 and pressure(q, gamma) > 0


def physical_flux(q, gamma):
    if gamma is None:
        return (q[0] ** 2 / 2,)
    rho, momentum, energy = q
    velocity = momentum / rho
    p = pressure(q, gamma)
    return momentum, momentum * velocity + p, (energy + p) * velocity


def exact_sqrt(q):
    num, den = isqrt(q.numerator), isqrt(q.denominator)
    if num**2 != q.numerator or den**2 != q.denominator:
        raise ValueError(f"non-square sound-speed radicand {q}")
    return Q(num, den)


def speed(q, gamma):
    if gamma is None:
        return abs(q[0])
    rho, momentum, _ = q
    return abs(momentum / rho) + exact_sqrt(gamma * pressure(q, gamma) / rho)


def minmod(a, b):
    return (1 if a > 0 else -1) * min(abs(a), abs(b)) if a * b > 0 else Q(0)


def slope(method, a, b):
    if method == "none":
        return (a + b) / 2
    if method == "minmod":
        return minmod(a, b)
    if method == "mc":
        return minmod(minmod(2 * a, 2 * b), (a + b) / 2)
    if method == "superbee":
        return max((minmod(2 * a, b), minmod(a, 2 * b)), key=abs)
    if a * b <= 0:
        return Q(0)
    if method == "vanleer":
        return 2 * a * b / (a + b)
    assert method == "vanalbada"
    return a * b * (a + b) / (a * a + b * b)


def solve(matrix, values):
    """Solve a small rational linear system by row reduction."""
    rows = [list(row) + [v] for row, v in zip(matrix, values, strict=True)]
    for column in range(len(rows)):
        pivot = next(i for i in range(column, len(rows)) if rows[i][column])
        rows[column], rows[pivot] = rows[pivot], rows[column]
        scale = rows[column][column]
        rows[column] = [value / scale for value in rows[column]]
        for i, row in enumerate(rows):
            if i != column:
                rows[i] = list(add_scaled(1, row, -row[column], rows[column]))
    return [row[-1] for row in rows]


def weno_edge(widths, means):
    """Fit candidate polynomials to cell means in owner-width units."""
    left = -HALF - (widths[0] + widths[1]) / widths[2]
    moments = []
    for width in widths:
        right = left + width / widths[2]
        moments.append(tuple(
            (right**k - left**k) / (k * (right - left)) for k in range(1, 6)
        ))
        left = right

    def candidates(data):
        return [solve([row[:3] for row in moments[j:j + 3]], data[j:j + 3])
                for j in range(3)]

    def edge(poly):
        c, b, a = poly
        return c + b / 2 + a / 4

    ideal = solve(
        [[Q(1)] * 3] + [[edge(p) for p in candidates([row[k] for row in moments])]
                         for k in (3, 4)],
        [Q(1), Q(1, 8), Q(1, 16)],
    )
    polys = candidates(means)
    weights = [d / (EPSILON + b*b + 13*a*a/3)**2
               for d, (_, b, a) in zip(ideal, polys, strict=True)]
    return sum(w * edge(p) for w, p in zip(weights, polys, strict=True)) / sum(weights)


def raw_pair(widths, cells, method, i):
    center = cells[i]
    if method == "first":
        return center, center
    n = len(cells)
    if method == "weno":
        def endpoint(direction):
            js = [(i + direction * offset) % n for offset in range(-2, 3)]
            stencil = [widths[j] for j in js]
            return tuple(weno_edge(stencil, [cells[j][k] for j in js])
                         for k in range(len(center)))
        return endpoint(-1), endpoint(1)

    l, r = (i - 1) % n, (i + 1) % n
    backward = 2 * widths[i] / (widths[l] + widths[i])
    forward = 2 * widths[i] / (widths[i] + widths[r])
    s = tuple(slope(method, backward * (c - a), forward * (b - c))
              for a, c, b in zip(cells[l], center, cells[r], strict=True))
    return add_scaled(1, center, -HALF, s), add_scaled(1, center, HALF, s)


def selected_pair(widths, cells, method, i, gamma):
    pair = raw_pair(widths, cells, method, i)
    fallback = gamma is not None and not all(admissible(q, gamma) for q in pair)
    if fallback:
        pair = cells[i], cells[i]
    if gamma is not None:
        assert all(admissible(q, gamma) for q in pair)
    return pair, fallback


def advance(widths, cells, method, dt, gamma, fixed_speed):
    selected = [selected_pair(widths, cells, method, i, gamma) for i in range(len(cells))]
    faces = []
    for i, ((_, left), _) in enumerate(selected):
        right = selected[(i + 1) % len(cells)][0][0]
        alpha = max(speed(left, gamma), speed(right, gamma)) if fixed_speed is None else fixed_speed
        average = add_scaled(HALF, physical_flux(left, gamma), HALF, physical_flux(right, gamma))
        faces.append(add_scaled(1, average, -alpha / 2, add_scaled(1, right, -1, left)))
    stage = tuple(add_scaled(1, q, -dt / h, add_scaled(1, faces[i], -1, faces[i - 1]))
                  for i, (h, q) in enumerate(zip(widths, cells, strict=True)))
    return stage, tuple(i for i, (_, fallback) in enumerate(selected) if fallback)


def totals(widths, cells):
    return tuple(sum(h * q for h, q in zip(widths, column, strict=True))
                 for column in zip(*cells, strict=True))


def render(values):
    return "(" + ", ".join(str(x) for x in values) + ")"


def show(label, widths, cells):
    print(f"  {label} means={' '.join(map(render, cells))} totals={render(totals(widths, cells))}")


def run(label, widths, initial, method, dt, gamma, order, fixed_speed=None):
    print(f"{label} {method} {'FE' if order == 1 else 'SSPRK' + str(order)} "
          f"widths={render(widths)} dt={dt} gamma={gamma} fixed_speed={fixed_speed}")
    initial_totals = totals(widths, initial)
    show("U0", widths, initial)
    fallback_history = []

    def step(tag, u):
        result, fallback = advance(widths, u, method, dt, gamma, fixed_speed)
        print(f"  {tag} fallback={fallback}")
        fallback_history.append(fallback)
        record(tag, result)
        return result

    def record(tag, u):
        assert totals(widths, u) == initial_totals
        show(tag, widths, u)

    y1 = step("Y1=FE(U0)", initial)
    if order == 1:
        return y1, fallback_history
    z2 = step("Z2=FE(Y1)", y1)
    if order == 2:
        out = blend(HALF, initial, HALF, z2)
    else:
        y2 = blend(Q(3, 4), initial, Q(1, 4), z2)
        record("Y2", y2)
        z3 = step("Z3=FE(Y2)", y2)
        out = blend(Q(1, 3), initial, Q(2, 3), z3)
    record("out", out)
    return out, fallback_history


def main():
    # Keep stdout byte-identical across LF and CRLF hosts.
    sys.stdout.reconfigure(newline="\n")
    # The second rational WENO stage can exceed Python's decimal-print limit.
    sys.set_int_max_str_digits(0)
    # Stationary contact, with a smooth periodic density profile represented by its
    # alternating cell averages. The first FE stage homogenizes density to one.
    a, b = Q(8, 13), Q(21, 11)
    wa, wb = b*b - 1, 1 - a*a
    contact_widths = (wa, wb) * 2
    contact = (state(a*a, 0, HALF), state(b*b, 0, HALF)) * 2
    contact_dt = a * wa * wb / (wa + wb)
    for method in METHODS:
        for order in (1, 2, 3):
            out, fallback = run("physical-contact", contact_widths, contact, method,
                                contact_dt, TWO, order)
            assert not any(fallback)
            if order == 1:
                assert out == (state(1, 0, HALF),) * 4
            if order == 2:
                assert out == blend(HALF, contact, HALF, (state(1, 0, HALF),) * 4)
            if order == 3:
                assert out == (state(Q(4777, 6422), 0, HALF),
                               state(Q(14417, 6897), 0, HALF)) * 2

    widths = state(1, Q(3, 2), 1, HALF)
    smooth = tuple(state(rho, 0, 1) for rho in (1, Q(5, 4), 1, Q(3, 4)))
    smooth_y1 = state(Q(119, 96), Q(1793, 1440), Q(199, 160), Q(1793, 1440),
                      Q(359, 288), Q(239, 192), Q(677, 544))
    for method, expected_density in zip(METHODS, smooth_y1, strict=True):
        for order in (1, 2, 3):
            out, fallback = run("smooth-fixed-speed", widths, smooth, method,
                                Q(1, 32), TWO, order, fixed_speed=TWO)
            assert not any(fallback)
            if order == 1:
                assert out[1][0] == expected_density

    # FVT lines 11–20 and reconstructed E-T/E-A lines 9–18.
    pinned = (state(1, -3, 5), state(1, -2, 3), state(1, -1, 3))
    unit = state(1, 1, 1)
    raw = raw_pair(unit, pinned, "minmod", 1)
    selected, fallback = selected_pair(unit, pinned, "minmod", 1, TWO)
    assert tuple(pressure(q, TWO) for q in raw) == (Q(-1, 8), Q(15, 8))
    assert fallback and selected == (pinned[1], pinned[1])
    print(f"pinned-minmod pressures={render(tuple(pressure(q, TWO) for q in raw))} "
          f"selected={' '.join(map(render, selected))}")

    stressed = (*pinned, pinned[2])
    fallback_widths = state(1, 1, 1, 2)
    _, fallback = run("fallback-fixed-speed", fallback_widths, stressed,
                      "minmod", Q(1, 1024), TWO, 3, fixed_speed=Q(5))
    assert fallback == [(1,), (1,), (1,)]
    y1, _ = advance(fallback_widths, stressed, "minmod", Q(1, 1024), TWO, Q(5))
    assert y1[1] == state(Q(1023, 1024), Q(-2045, 1024), Q(6143, 2048))

    gamma = Q(7, 5)
    constant = (state(7, 7, 16),) * 4
    for mesh in (widths, state(1, 1, 1, 1)):
        for method in (*METHODS, "weno"):
            for order in (2, 3):
                out, fallback = run("constant", mesh, constant, method, Q(1, 16), gamma, order)
                assert out == constant and not any(fallback)

    scalar = tuple(state(x) for x in (0, Q(1, 4), 0, Q(-1, 4)))
    uniform = state(1, 1, 1, 1)
    for mesh in (widths, uniform):
        for method in ("first", "weno"):
            for order in ((2, 3) if method == "first" else (2,)):
                out, _ = run("burgers", mesh, scalar, method, Q(1, 16), None, order)
                if mesh == widths and method == "first" and order == 2:
                    assert out[0] == state(Q(47, 2359296))
                if mesh == uniform and method == "weno":
                    assert out[1][0] == -out[3][0]
    y1, _ = advance(uniform, scalar, "weno", Q(1, 16), None, None)
    assert y1[1] == state(Q(13101135240449, 52528384210400))

    scalar_constant = (state(Q(1, 4)),) * 4
    for mesh in (widths, uniform):
        for method, order in (("first", 2), ("first", 3), ("weno", 2)):
            out, _ = run("constant-burgers", mesh, scalar_constant, method, Q(1, 16), None, order)
            assert out == scalar_constant and totals(mesh, out) == (Q(1),)


if __name__ == "__main__":
    main()
