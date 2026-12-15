"""Independent exact controls for the frozen Cartesian Burgers entropy cases."""

from fractions import Fraction as Q
import json

from high_order_binary64_oracle import weno_uniform


LIMIT = Q(1, 3)
EPSILON = Q(1, 2**20)


def periodic_faces(nx, ny, dx, dy):
    """Use each owner's positive x or y face once, including short periodic axes."""
    for axis, length in enumerate((dy, dx)):
        for y in range(ny):
            for x in range(nx):
                owner = y * nx + x
                neighbor = y * nx + (x + 1) % nx if axis == 0 else ((y + 1) % ny) * nx + x
                yield owner, neighbor, length


def rusanov(left, right):
    speed = max(abs(left), abs(right))
    return (left**2 + right**2) / 4 - speed * (right - left) / 2


def first_order(state, faces, volume, dt):
    divergence = [Q(0) for _ in state]
    rates = [Q(0) for _ in state]
    production = Q(0)
    for left, right, length in faces:
        transfer = length * rusanov(state[left], state[right])
        divergence[left] += transfer
        divergence[right] -= transfer
        rate = length * max(abs(state[left]), abs(state[right]))
        rates[left] += rate
        rates[right] += rate
        production += (state[left] - state[right]) * transfer
    output, change = balance(state, divergence, production, volume, dt)
    return output, change, max(rates) * dt / volume


def balance(state, divergence, production, volume, dt):
    assert sum(divergence) == 0
    output = [value - dt * outward / volume for value, outward in zip(state, divergence)]
    change = volume * (sum(v**2 for v in output) - sum(u**2 for u in state)) / 2
    square = sum(outward**2 / volume for outward in divergence)
    assert change == -dt * production + dt**2 * square / 2
    assert sum(state) == sum(output)
    return output, change


def transverse_constant_weno(row):
    """The x transfers after the proved row-translation and quadrature reduction."""
    n = len(row)
    forward, backward = [], []
    for i in range(n):
        stencil = tuple(row[(i + offset) % n] for offset in range(-2, 3))
        forward.append(weno_uniform(stencil, EPSILON))
        backward.append(weno_uniform(stencil[::-1], EPSILON))
    return [rusanov(forward[i], backward[(i + 1) % n]) for i in range(n)]


def transverse_constant_muscl(row):
    n = len(row)
    half_slopes = []
    for i, current in enumerate(row):
        b = current - row[i - 1]
        f = row[(i + 1) % n] - current
        half_slopes.append(b * f / (b + f) if b * f > 0 else Q(0))
    return [rusanov(value + half_slopes[i], row[(i + 1) % n] - half_slopes[(i + 1) % n])
            for i, value in enumerate(row)]


def repeated_rows(row, transfer_function):
    n = len(row)
    width = Q(1, n)
    dt = width / (16 * max(map(abs, row)))
    transfer = [value * width for value in transfer_function(row)]
    # The two y-normal transfers in each row are translations of one another.
    # They cancel in the residual, and their jumps vanish in the work sum.
    dx_flux = [value - transfer[i - 1] for i, value in enumerate(transfer)]
    production = n * sum((value - row[(i + 1) % n]) * transfer[i] for i, value in enumerate(row))
    state = row * n
    output, change = balance(state, dx_flux * n, production, width**2, dt)
    first, first_change, courant = first_order(state, periodic_faces(n, n, width, width), width**2, dt)
    assert output != first and courant <= LIMIT and first_change < 0
    square = sum(value**2 / width**2 for value in dx_flux * n)
    accept = production >= 0 and dt * square <= 2 * production
    assert accept == (change <= 0)
    return {"courant": str(courant), "high_order": accept,
            "candidate_change": str(change), "fallback_change": str(first_change)}


def main():
    controls = {}
    rectangular = [Q(1 + x + 2 * y, 8) for y in range(3) for x in range(2)]
    faces = list(periodic_faces(2, 3, Q(1, 2), Q(1, 3)))
    assert len(faces) == 12
    _, change, courant = first_order(rectangular, faces, Q(1, 6), Q(1, 64))
    assert change < 0 and courant == Q(15, 128)
    controls["rectangle"] = {"faces": len(faces), "change": str(change), "courant": str(courant)}
    seeds = [Q(k, 4) for k in (4, 5, 6, 7, 6, 5, 4, 3)]
    for name, transfer_function in (("muscl", transverse_constant_muscl), ("weno", transverse_constant_weno)):
        controls[name] = repeated_rows(seeds, transfer_function)
        assert controls[name]["high_order"]
    x = [Q(2 * i + 1, 16) for i in range(8)]
    controls["weno_fallback"] = repeated_rows([1 - 4 * (xi * (1 - xi))**3 for xi in x], transverse_constant_weno)
    assert not controls["weno_fallback"]["high_order"]
    print(json.dumps(controls, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
