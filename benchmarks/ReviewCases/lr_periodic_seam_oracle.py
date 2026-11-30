"""Independent rational controls for the LR periodic-seam amendment."""

from fractions import Fraction as Q

from fixed_mesh_linear_oracle import evaluate, gradients
from periodic_mesh_oracle import add, cross, polygon_moments, scale, sub


def grid(n, shear):
    def vertex(i, j):
        return Q(i, n) + shear * Q(j, n), Q(j, n)

    polygons = [
        [vertex(i, j), vertex(i + 1, j), vertex(i + 1, j + 1), vertex(i, j + 1)]
        for j in range(n) for i in range(n)
    ]
    centers = [polygon_moments(polygon)[1] for polygon in polygons]
    rows = [
        (
            (j * n + (i + 1) % n, (Q(i == n - 1), Q(0))),
            (((j + 1) % n) * n + i, scale((shear, Q(1)), j == n - 1)),
        )
        for j in range(n) for i in range(n)
    ]
    return polygons, centers, rows


def recover(centers, rows, field, i):
    # Reuse the accepted oracle's elimination on points lifted into cell i's chart.
    (j, east_period), (k, north_period) = rows[i]
    points = [centers[i], add(centers[j], east_period), add(centers[k], north_period)]
    return gradients(points, [(1, 2)], [field[i], field[j], field[k]])[0]


def trace(field, cell_gradients, slots):
    return tuple(evaluate(field[i], cell_gradients[i], offset) for i, offset in slots)


def check_seams():
    polygons, centers, rows = grid(2, Q(1, 2))
    field = [1, 3, 2, 7]
    fitted = [recover(centers, rows, field, i) for i in range(4)]
    constant = [9] * 4
    constant_fit = [recover(centers, rows, constant, i) for i in range(4)]
    assert constant_fit == [(0, 0)] * 4
    assert fitted[3] == (-10, -3)

    owner = 3
    east, north = [sub(add(centers[head], period), centers[owner]) for head, period in rows[owner]]
    assert (east, north) == ((Q(1, 2), 0), (Q(1, 4), Q(1, 2)))
    assert cross(east, north) == Q(1, 4)
    for direction, expected, wrong_offset in [
        (0, (Q(9, 2), Q(-1, 2)), (Q(9, 2), Q(9, 2))),
        (1, (5, 1), (5, 5)),
    ]:
        head, period = rows[owner][direction]
        a, b = polygons[owner][direction + 1:direction + 3]
        midpoint = scale(add(a, b), Q(1, 2))
        tail_offset = sub(midpoint, centers[owner])
        head_offset = sub(midpoint, add(centers[head], period))
        slots = ((owner, tail_offset), (head, head_offset))
        assert trace(field, fitted, slots) == expected
        assert trace(field, fitted, slots[::-1]) == expected[::-1]
        assert trace(constant, constant_fit, slots) == (9, 9)
        assert trace(field, [(0, 0)] * 4, slots) == (field[owner], field[head])
        assert trace(field, fitted, ((owner, tail_offset), (head, tail_offset))) == wrong_offset
        canonical_offset = sub(midpoint, centers[head])
        assert trace(field, fitted, ((owner, tail_offset), (head, canonical_offset))) != expected
        assert sub(centers[head], centers[owner]) != (east, north)[direction]

        # Move labels without exchanging the physical endpoint slots.
        c = lambda i: (i + 1) % 4
        e = lambda f: (f + 3) % 8
        moved_centers = {c(i): x for i, x in enumerate(centers)}
        moved_rows = {c(i): tuple((c(j), p) for j, p in row) for i, row in enumerate(rows)}
        moved_field = {c(i): value for i, value in enumerate(field)}
        moved_fit = {c(i): recover(moved_centers, moved_rows, moved_field, c(i)) for i in range(4)}
        assert moved_fit == {c(i): value for i, value in enumerate(fitted)}
        face = owner + direction * 4
        moved_faces = {e(face): tuple((c(i), offset) for i, offset in slots)}
        assert trace(moved_field, moved_fit, moved_faces[e(face)]) == expected


def check_affine_chart():
    polygons, centers, rows = grid(3, Q(1, 2))
    affine = lambda p: 4 + 2 * p[0] - 3 * p[1]
    field = list(map(affine, centers))
    mid = scale(add(*polygons[0][1:3]), Q(1, 2))
    fitted = {i: recover(centers, rows, field, i) for i in (0, 1, 2)}
    assert all(period == (0, 0) for i in (0, 1) for _, period in rows[i])
    assert fitted[0] == fitted[1] == (2, -3)
    assert trace(field, fitted, tuple((i, sub(mid, centers[i])) for i in (0, 1))) == (affine(mid),) * 2
    assert fitted[2] != (2, -3)


if __name__ == "__main__":
    check_seams()
    check_affine_chart()
    print("LR periodic seam oracle passed")
