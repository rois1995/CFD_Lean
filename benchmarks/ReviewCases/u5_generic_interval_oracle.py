"""Independent rational layer and tableau replay for the three-cell U5 fixture."""

from fractions import Fraction as Q

from e1i_burgers_oracle import Dyadic

CELLS = (1, 3, 4)
INITIAL = (1, -1, 2)
DT = Q(1, 8)
INCIDENCES = (0, 1, 1, 0, 1, 1, 2, 2)
FACES = ((0, None, 3, -1), (1, 1, None, 1), (0, 1, None, 1),
         (1, 2, None, 1), (2, None, -2, 1))
GRID = 2**32


def interval(q):
    return Dyadic(0, 0, GRID).round(q, q)


def layers(state, scalar):
    traces = [state[i] for i in INCIDENCES]
    transfers = []
    residual = [scalar(0) for _ in CELLS]
    half = scalar(Q(1, 2))
    for owner, neighbor, outside, area in FACES:
        right = scalar(outside) if neighbor is None else state[neighbor]
        transfer = scalar(area) * ((state[owner] + right) * half)
        transfers.append(transfer)
        residual[owner] = residual[owner] + transfer
        if neighbor is not None:
            residual[neighbor] = residual[neighbor] - transfer
    mass = [(scalar(1) / scalar(dx)) * r for dx, r in zip(CELLS, residual, strict=True)]
    fe = [u - scalar(DT) * r for u, r in zip(state, mass, strict=True)]
    return dict(traces=traces, transfers=transfers, scatter=residual, mass=mass, fe=fe)


def stages(initial, scalar):
    def step(state):
        return layers(state, scalar)["fe"]

    def mix(a, left, b, right):
        return [scalar(a) * u + scalar(b) * v for u, v in zip(left, right, strict=True)]

    first = step(initial)
    second = step(first)
    blended = mix(Q(3, 4), initial, Q(1, 4), second)
    third = step(blended)
    return [initial, first, second, blended, third, mix(Q(1, 3), initial, Q(2, 3), third)]


def observations():
    initial, bounded = list(map(Q, INITIAL)), list(map(interval, INITIAL))

    def observe(boxes, exact):
        rows = []
        for box, value in zip(boxes, exact, strict=True):
            assert box.lo <= value <= box.hi
            rows.append([str(box.lo), str(box.hi), str(value)])
        return rows

    exact_layers, interval_layers = layers(initial, Q), layers(bounded, interval)
    ssp = [observe(v, q) for v, q in zip(stages(bounded, interval), stages(initial, Q), strict=True)]
    return {"layers": {key: observe(interval_layers[key], exact_layers[key]) for key in exact_layers},
            "fe": ssp[:2], "ssprk3": ssp, "negative_controls": True}
