"""Independent rational controls for scalar continuity and component-coupled periodic stepping."""

from fractions import Fraction as Q

from lr_periodic_seam_oracle import trace
from md_burgers_2d_oracle import check as check_burgers, fixture, slopes
from md_muscl_exec_oracle import check as check_advection
from periodic_mesh_oracle import scale


def pairs_and_factors(geometry, u, mode, supplied):
    centers, rows, faces, _ = geometry
    by_component = []
    factors = []
    for j, component in enumerate(zip(*u, strict=True)):
        field = dict(enumerate(component))
        if mode == "first":
            gradients = dict.fromkeys(field, (0, 0))
            phi = dict.fromkeys(field, 0)
        else:
            gradients, phi = slopes(field, centers, rows, faces)
            if supplied is not None:
                phi = {i: supplied[i][j] for i in field}
            elif mode == "none":
                phi = dict.fromkeys(field, 1)
            gradients = {i: scale(gradients[i], phi[i]) for i in field}
        factors.append(tuple(phi.values()))
        by_component.append({f: trace(field, gradients, slots) for f, (slots, _) in faces.items()})

    pairs = {f: tuple(zip(*(component[f] for component in by_component), strict=True)) for f in faces}
    return pairs, tuple(factors)


def coupled_transfer(area, left, right):
    """Test flux with an off-diagonal central term and one shared dissipation."""
    projection = area[0] + 2 * area[1]
    return tuple((projection * (left[1-j] + right[1-j])
                  - abs(projection) * (right[j] - left[j])) / 2 for j in range(2))


def spatial(geometry, u, mode, supplied=None):
    pairs, factors = pairs_and_factors(geometry, u, mode, supplied)
    residual = [[Q(0), Q(0)] for _ in u]
    transfers = {}
    for f, (slots, area) in geometry[2].items():
        transfers[f] = coupled_transfer(area, *pairs[f])
        for sign, (cell, _) in zip((1, -1), slots, strict=True):
            for j, value in enumerate(transfers[f]):
                residual[cell][j] += sign * value
    assert tuple(map(sum, zip(*residual, strict=True))) == (0, 0)
    return pairs, factors, transfers, tuple(map(tuple, residual))


def step(geometry, u, mode, dt, supplied=None):
    _, _, _, residual = spatial(geometry, u, mode, supplied)
    return tuple(tuple(value - dt * change / geometry[3][cell]
                       for value, change in zip(mean, row, strict=True))
                 for cell, (mean, row) in enumerate(zip(u, residual, strict=True)))


def blend(a, u, b, v):
    return tuple(tuple(a*x + b*y for x, y in zip(l, r, strict=True))
                 for l, r in zip(u, v, strict=True))


def stages(u, advance):
    u1 = advance(u)
    e2 = advance(u1)
    w = blend(Q(3, 4), u, Q(1, 4), e2)
    ew = advance(w)
    return u1, e2, w, ew, blend(Q(1, 2), u, Q(1, 2), e2), blend(Q(1, 3), u, Q(2, 3), ew)


INITIAL = tuple(tuple(map(Q, row)) for row in ((-2, -1), (0, 3), (-1, 7), (4, 0)))
DT = Q(1, 32)
SHEARED_CELL_ONE = {
    "first": ((Q(1, 2), Q(21, 8)), (Q(7, 16), Q(171, 64)), (Q(85, 192), Q(683, 256))),
    "none": ((Q(7, 8), Q(17, 8)), (Q(21, 32), Q(75, 32)), (Q(133, 192), Q(443, 192))),
    "bj": ((Q(1, 2), Q(19, 8)), (Q(7, 16), Q(159, 64)), (Q(85, 192), Q(633, 256))),
}


def check_coupled():
    for shear in (Q(0), Q(1, 2)):
        geometry = fixture(shear)
        for mode in ("first", "none", "bj"):
            results = stages(INITIAL, lambda u: step(geometry, u, mode, DT))
            if shear:
                assert tuple(results[k][1] for k in (0, 4, 5)) == SHEARED_CELL_ONE[mode]
            for u in results:
                assert tuple(sum(geometry[3][i] * x for i, x in enumerate(column))
                             for column in zip(*u, strict=True)) == (Q(1, 4), Q(9, 4))
        first = stages(INITIAL, lambda u: step(geometry, u, "first", DT))
        zeros = ((0, 0),) * len(INITIAL)
        zero = stages(INITIAL, lambda u: step(geometry, u, "bj", DT, zeros))
        assert spatial(geometry, INITIAL, "first") == spatial(geometry, INITIAL, "bj", zeros)
        assert zero == first

    geometry = fixture(Q(1, 2))
    pairs, factors, transfers, residual = spatial(geometry, INITIAL, "bj")
    assert factors == ((0, 1, Q(2, 5), 0), (0, 0, 0, 0))
    assert pairs[7] == ((4, 0), (-2, 3))
    assert transfers[7] == (Q(9, 2), Q(-1, 2))
    assert residual[1] == (-4, 5)
    supplied = ((0, 0), (0, 1), (0, 0), (1, 0))
    pairs, _, transfers, _ = spatial(geometry, INITIAL, "bj", supplied)
    assert pairs[7] == ((2, 0), (0, Q(9, 2)))
    assert transfers[7] == (Q(13, 4), Q(-5, 4))


if __name__ == "__main__":
    check_advection()
    check_burgers()
    check_coupled()
    print("Periodic unified rational oracle passed")
