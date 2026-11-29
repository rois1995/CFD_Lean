"""Exact review control for the oriented linear reconstruction proposal."""

from fractions import Fraction as Q


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def gradients(points, stencil, field):
    result = [None] * len(points)
    for i, (j, k) in enumerate(stencil):
        a, b = sub(points[j], points[i])
        c, d = sub(points[k], points[i])
        r, s = field[j] - field[i], field[k] - field[i]
        # Pivot by row, then eliminate. The proposal uses a direct determinant formula.
        if a == 0:
            a, b, c, d, r, s = c, d, a, b, s, r
        if a == 0 or d - c * b / a == 0:
            raise ValueError("singular stencil")
        gy = (s - c * r / a) / (d - c * b / a)
        result[i] = ((r - b * gy) / a, gy)
    return result


def evaluate(mean, gradient, offset):
    return mean + sum(g * dx for g, dx in zip(gradient, offset))


def traces(points, faces, field, gradients_at_cells):
    return [
        tuple(evaluate(field[i], gradients_at_cells[i], sub(point, points[i])) for i in (left, right))
        for left, right, point in faces
    ]


def check():
    half = Q(1, 2)
    three_halves = Q(3, 2)
    points = [(half, half), (three_halves, half), (half, three_halves), (three_halves, three_halves)]
    faces = [(0, 1, (1, half)), (2, 3, (1, three_halves)), (0, 2, (half, 1)), (1, 3, (three_halves, 1))]
    stencil = [(1, 3), (3, 0), (0, 3), (0, 2)]
    east = (2, half)
    non_affine = [1, 3, 2, 7]

    determinants = []
    for i, (j, k) in enumerate(stencil):
        a, b = sub(points[j], points[i])
        c, d = sub(points[k], points[i])
        determinants.append(a * d - b * c)
    assert determinants == [1, 1, 1, -1]
    assert [Q(11, 2) + 2 * x - 3 * y for x, y in points] == [5, 7, 2, 4]

    for field, expected_gradients, expected_traces, expected_east in [
        ([9] * 4, [(0, 0)] * 4, [(9, 9)] * 4, 9),
        ([5, 7, 2, 4], [(2, -3)] * 4, [(6, 6), (3, 3), (Q(7, 2),) * 2, (Q(11, 2),) * 2], 8),
        (non_affine, [(2, 4), (2, 4), (5, 1), (5, 1)],
         [(2, 2), (Q(9, 2),) * 2, (3, Q(3, 2)), (5, Q(13, 2))], 4),
    ]:
        g = gradients(points, stencil, field)
        assert g == expected_gradients
        assert traces(points, faces, field, g) == expected_traces
        assert evaluate(field[1], g[1], sub(east, points[1])) == expected_east

    field = non_affine
    g = gradients(points, stencil, field)
    left, right, point = faces[2]
    assert traces(points, [(right, left, point)], field, g) == [(Q(3, 2), 3)]
    assert tuple(evaluate(field[i], g[i], point) for i in (left, right)) == (6, Q(11, 2))
    assert tuple(evaluate(field[i], g[i], sub(point, points[left])) for i in (left, right)) == (3, Q(5, 2))
    assert traces(points, [faces[2]], field, [(0, 0)] * 4) == [(1, 2)]

    cell = [(i + 1) % 4 for i in range(4)]
    face = [(i + 3) % 4 for i in range(4)]
    old_cell = [cell.index(i) for i in range(4)]
    old_face = [face.index(i) for i in range(4)]
    new_points = [points[i] for i in old_cell]
    new_field = [field[i] for i in old_cell]
    new_stencil = [tuple(cell[j] for j in stencil[i]) for i in old_cell]
    new_faces = [(cell[i], cell[j], p) for i, j, p in (faces[f] for f in old_face)]
    new_g = gradients(new_points, new_stencil, new_field)
    assert new_g == [g[i] for i in old_cell]
    assert traces(new_points, new_faces, new_field, new_g) == [
        (Q(9, 2), Q(9, 2)), (3, Q(3, 2)), (5, Q(13, 2)), (2, 2)
    ]

    boundary = {(1, False): (1, east)}
    new_boundary = {(3 - i, not side): (cell[owner], p) for (i, side), (owner, p) in boundary.items()}
    owner, p = new_boundary[(2, True)]
    assert evaluate(new_field[owner], new_g[owner], sub(p, new_points[owner])) == 4

    try:
        gradients(points, [(1, 1), *stencil[1:]], field)
    except ValueError as error:
        assert str(error) == "singular stencil"
    else:
        raise AssertionError("singular stencil was accepted")


if __name__ == "__main__":
    check()
    print("Fixed-mesh linear reconstruction oracle passed")
