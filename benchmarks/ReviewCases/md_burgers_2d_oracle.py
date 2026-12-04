"""Exact rational controls for periodic Burgers transfers and stage-local stepping."""

from fractions import Fraction as Q

from lr_periodic_seam_oracle import grid, recover, trace
from md_muscl_exec_oracle import combine
from md_muscl_oracle import face_records, limited_factors
from periodic_mesh_oracle import polygon_moments, scale


def transfer(area, left, right):
    projection = sum(area)
    return (projection * (left**2 + right**2)
            - 2 * abs(projection) * max(abs(left), abs(right)) * (right - left)) / 4


def fixture(shear):
    polygons, centers, rows = grid(2, shear)
    faces = face_records(polygons, centers, rows)
    volumes = {i: polygon_moments(polygon)[0] for i, polygon in enumerate(polygons)}
    return dict(enumerate(centers)), dict(enumerate(rows)), faces, volumes


def slopes(field, centers, rows, faces):
    gradients = {i: recover(centers, rows, field, i) for i in field}
    return gradients, limited_factors(field, gradients, faces)


def euler(field, geometry, mode, timestep, supplied_factors=None):
    centers, rows, faces, volumes = geometry
    if mode == "first":
        gradients = dict.fromkeys(field, (0, 0))
    else:
        gradients, factors = slopes(field, centers, rows, faces)
        if supplied_factors is not None:
            factors = supplied_factors
        elif mode == "none":
            factors = dict.fromkeys(field, 1)
        gradients = {i: scale(gradients[i], factors[i]) for i in field}

    residual = dict.fromkeys(field, Q(0))
    for slots, area in faces.values():
        ((owner, _), (neighbor, _)) = slots
        flux = transfer(area, *trace(field, gradients, slots))
        residual[owner] += flux
        residual[neighbor] -= flux
    assert sum(residual.values()) == 0
    return {i: field[i] - timestep * residual[i] / volumes[i] for i in field}


def stages(field, step):
    u1 = step(field)
    u2 = step(u1)
    w = combine(Q(3, 4), field, Q(1, 4), u2)
    ew = step(w)
    return u1, u2, w, ew, combine(Q(1, 2), field, Q(1, 2), u2), combine(Q(1, 3), field, Q(2, 3), ew)


def relabel(geometry, cell, face):
    centers, rows, faces, volumes = geometry
    return (
        {cell[i]: p for i, p in centers.items()},
        {cell[i]: tuple((cell[j], period) for j, period in row) for i, row in rows.items()},
        {face[f]: (tuple((cell[i], offset) for i, offset in slots), area)
         for f, (slots, area) in reversed(faces.items())},
        {cell[i]: volume for i, volume in volumes.items()},
    )


def check():
    dt = Q(1, 32)
    field = dict(enumerate(map(Q, (-2, 0, -1, 4))))
    constant = dict.fromkeys(field, Q(-3))
    zero = dict.fromkeys(field, Q(0))
    cell = (2, 0, 3, 1)
    face = (3, 1, 4, 6, 2, 7, 0, 5)
    moved_field = {cell[i]: value for i, value in field.items()}

    # East seam for shears 1/2, 1 and 3/2, plus the north seam.
    for shear, expected in ((Q(1, 2), Q(17, 4)), (Q(1), Q(0)), (Q(3, 2), Q(7, 4))):
        _, _, faces, _ = fixture(shear)
        east = faces[3][1]
        assert transfer(east, Q(4), Q(-2)) == expected
        assert transfer(scale(east, -1), Q(-2), Q(4)) == -expected
        assert transfer(faces[7][1], Q(4), Q(-2)) == Q(17, 2)

    for shear in (Q(0), Q(1, 2), Q(1), Q(3, 2)):
        geometry = fixture(shear)
        volumes = geometry[3]
        moved_geometry = relabel(geometry, cell, face)
        for mode in ("first", "none", "bj"):
            def step(u):
                return euler(u, geometry, mode, dt)

            results = stages(field, step)
            assert all(sum(volumes[i] * u[i] for i in field) == Q(1, 4) for u in results)
            assert all(u == constant for u in stages(constant, step))
            moved = stages(moved_field, lambda u: euler(u, moved_geometry, mode, dt))
            assert moved == tuple({cell[i]: value for i, value in u.items()} for u in results)

        first = stages(field, lambda u: euler(u, geometry, "first", dt))
        forced_zero = stages(field, lambda u: euler(u, geometry, "bj", dt, zero))
        assert first == forced_zero

    geometry = fixture(Q(1, 2))
    expected = {
        "first": ((Q(-7, 4), Q(7, 8), Q(-1, 2), Q(19, 8)),
                  Q(977, 2048), Q(294434837, 536870912)),
        "none": ((Q(-51, 32), Q(5, 16), Q(-43, 64), Q(189, 64)),
                 Q(49635, 262144), Q(693146373595, 3298534883328)),
        "bj": ((Q(-139, 80), Q(7, 8), Q(-77, 160), Q(75, 32)),
               Q(300379, 655360), Q(9371940566110156751, 17549579968839680000)),
    }
    for mode, answer in expected.items():
        u1, _, _, _, rk2, rk3 = stages(field, lambda u: euler(u, geometry, mode, dt))
        assert (tuple(u1.values()), rk2[1], rk3[1]) == answer

    factors = slopes(field, *geometry[:3])[1]
    assert tuple(factors.values()) == (0, 1, Q(2, 5), 0)
    limited = stages(field, lambda u: euler(u, geometry, "bj", dt))
    stale = stages(field, lambda u: euler(u, geometry, "bj", dt, factors))
    assert all(limited[k] != stale[k] for k in (4, 5))


if __name__ == "__main__":
    check()
    print("Periodic Burgers rational oracle passed")
