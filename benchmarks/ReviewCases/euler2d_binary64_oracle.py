"""Independent binary64 replay of the indexed Euler Rusanov step."""

from math import sqrt
from struct import pack, unpack


def words(states):
    return [[unpack(">Q", pack(">d", value))[0] for value in state] for state in states]


def pressure(state, gamma):
    rho, mx, my, energy = state
    return (gamma - 1) * (energy - (mx * mx + my * my) / (2 * rho))


def transfer(left, right, area, gamma):
    ax, ay = area
    length = sqrt(ax * ax + ay * ay)

    def evaluate(state):
        rho, mx, my, energy = state
        normal = mx * ax + my * ay
        velocity = normal / rho
        p = pressure(state, gamma)
        flux = (normal, mx * velocity + p * ax, my * velocity + p * ay, (energy + p) * velocity)
        speed = abs(velocity) + sqrt(gamma * p / rho) * length
        return flux, speed

    fl, al = evaluate(left)
    fr, ar = evaluate(right)
    half_speed = max(al, ar) * 0.5
    return [0.5 * (l + r) - half_speed * (qr - ql)
            for l, r, ql, qr in zip(fl, fr, left, right, strict=True)]


def replay(case):
    gamma, dt = case["model"]["gamma"], case["time"]["dt"]
    mesh = case["mesh"]
    states = []
    for cell in case["initial_condition"]["values"]:
        rho, p = cell["density"], cell["pressure"]
        vx, vy = cell["velocity"]
        mx, my = rho * vx, rho * vy
        states.append([rho, mx, my, p / (gamma - 1) + (mx * vx + my * vy) / 2])

    rows = []
    for step in range(1, case["time"]["steps"] + 1):
        inside, outside = [], []
        residual = [[0.0] * 4 for _ in states]
        for face in mesh["faces"]:
            owner, neighbor = face["owner"], face["neighbour"]
            flux = transfer(states[owner], states[neighbor], face["area"], gamma)
            inside.append(flux)
            residual[owner] = [a + b for a, b in zip(residual[owner], flux, strict=True)]
            residual[neighbor] = [a - b for a, b in zip(residual[neighbor], flux, strict=True)]
        for face in mesh["boundaries"]:
            owner = face["owner"]
            flux = transfer(states[owner], states[owner], face["area"], gamma)
            outside.append(flux)
            residual[owner] = [a + b for a, b in zip(residual[owner], flux, strict=True)]
        states = [[u - (dt / cell["volume"]) * r for u, r in zip(state, total, strict=True)]
                  for cell, state, total in zip(mesh["cells"], states, residual, strict=True)]
        rows.append(dict(step=step, cells=words(states), interior=words(inside), boundary=words(outside)))
    return rows
