"""Compare native Euler FV1D-U output against an 80-digit Decimal reference.

The WENO endpoint fit uses the frozen oracle's independent exact-rational
moment solver on the Decimal stage data. Pressure, sound speed, the flux,
Forward Euler updates and the Shu–Osher blends use Decimal.
"""

from decimal import Decimal as D, localcontext
from fractions import Fraction
from pathlib import Path
import math
import struct
import subprocess
import sys

from fv1d_unified_oracle import weno_edge

WIDTHS = (D(1), D("1.5"), D(1), D("0.5"))
TOLERANCE = D("2e-13")


def initial():
    return tuple(
        tuple(D(value.numerator) / D(value.denominator) for value in map(Fraction, row))
        for row in (("1", "1/8", "1"), ("5/4", "1/5", "9/8"),
                    ("1", "1/7", "5/4"), ("3/4", "-1/16", "7/8"))
    )


def pressure(q):
    rho, momentum, energy = q
    return energy - momentum * momentum / (2 * rho)


def admissible(q):
    return q[0] > 0 and pressure(q) > 0


def flux(q):
    rho, momentum, energy = q
    velocity = momentum / rho
    p = pressure(q)
    return (momentum, momentum * velocity + p, (energy + p) * velocity)


def speed(q):
    return abs(q[1] / q[0]) + (2 * pressure(q) / q[0]).sqrt()


def blend(a, u, b, v):
    return tuple(tuple(a * x + b * y for x, y in zip(q, r, strict=True))
                 for q, r in zip(u, v, strict=True))


def van_leer(a, b):
    return 2 * a * b / (a + b) if a * b > 0 else D(0)


def traces(u, i, weno):
    n = len(u)
    if weno:
        def edge(direction, component):
            stencil = [(i + direction * offset) % n for offset in range(-2, 3)]
            value = weno_edge([Fraction(WIDTHS[j]) for j in stencil],
                              [Fraction(u[j][component]) for j in stencil])
            return D(value.numerator) / D(value.denominator)
        return tuple(tuple(edge(direction, k) for k in range(3)) for direction in (-1, 1))

    left, right = (i - 1) % n, (i + 1) % n
    backward = 2 * WIDTHS[i] / (WIDTHS[left] + WIDTHS[i])
    forward = 2 * WIDTHS[i] / (WIDTHS[i] + WIDTHS[right])
    half_slopes = tuple(
        van_leer(backward * (q - l), forward * (r - q)) / 2
        for l, q, r in zip(u[left], u[i], u[right], strict=True)
    )
    return tuple(tuple(q + side * delta for q, delta in zip(u[i], half_slopes, strict=True))
                 for side in (-1, 1))


def forward_euler(u, weno):
    assert all(map(admissible, u))
    pairs = [traces(u, i, weno) for i in range(len(u))]
    pairs = [pair if all(map(admissible, pair)) else (q, q)
             for q, pair in zip(u, pairs, strict=True)]
    faces = []
    for i, (_, left) in enumerate(pairs):
        right = pairs[(i + 1) % len(u)][0]
        alpha = max(speed(left), speed(right))
        faces.append(tuple((fl + fr - alpha * (r - l)) / 2
                           for fl, fr, l, r in zip(flux(left), flux(right), left, right, strict=True)))
    return tuple(
        tuple(q - (outgoing - incoming) / (32 * WIDTHS[i])
              for q, outgoing, incoming in zip(u[i], faces[i], faces[i - 1], strict=True))
        for i in range(len(u))
    )


def reference(weno):
    u = initial()
    if not weno:
        left, right = traces(u, 0, False)
        assert left[0] != right[0]
    z2 = forward_euler(forward_euler(u, weno), weno)
    if weno:
        return blend(D("0.5"), u, D("0.5"), z2)
    y2 = blend(D("0.75"), u, D("0.25"), z2)
    return blend(D(1)/3, u, D(2)/3, forward_euler(y2, weno))


def main():
    root = Path.cwd() if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]
    control = Path("benchmarks/ReviewCases/FV1DUnifiedPhysical.lean")
    output = Path(sys.argv[1]).read_text() if len(sys.argv) > 1 else subprocess.check_output(
        ["lake", "env", "lean", "--run", str(control)], cwd=root, text=True)
    lines = [line.split() for line in output.splitlines() if line.strip()]
    assert [line[0] for line in lines] == ["muscl-rk3", "weno-rk2"], output
    with localcontext() as ctx:
        ctx.prec = 80
        for line in lines:
            method, *bits = line
            actual = [struct.unpack(">d", int(value).to_bytes(8, "big"))[0] for value in bits]
            expected = [value for row in reference(method == "weno-rk2") for value in row]
            assert len(actual) == len(expected)
            assert all(map(math.isfinite, actual))
            error = max(abs(D.from_float(x) - y) for x, y in zip(actual, expected, strict=True))
            assert error <= TOLERANCE, f"{method}: max abs error {error:.3E} > {TOLERANCE}"
            print(f"{method}: max abs error {error:.3E} (tolerance {TOLERANCE})")


if __name__ == "__main__":
    main()
