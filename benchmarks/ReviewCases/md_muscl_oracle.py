"""Independent exact controls for periodic scalar MUSCL reconstruction and stepping."""

from fractions import Fraction as Q

from lr_periodic_seam_oracle import grid, recover, trace
from periodic_mesh_oracle import add, polygon_moments, scale, sub


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def face_records(polygons, centers, rows):
    count = len(centers)
    faces = {}
    for direction in range(2):
        for i, polygon in enumerate(polygons):
            j, period = rows[i][direction]
            left, right = polygon[direction + 1:direction + 3]
            midpoint = scale(add(left, right), Q(1, 2))
            lifted_center = add(centers[j], period)
            offsets = sub(midpoint, centers[i]), sub(midpoint, lifted_center)
            displacement = sub(lifted_center, centers[i])
            assert offsets == (scale(displacement, Q(1, 2)), scale(displacement, Q(-1, 2)))
            x, y = sub(right, left)
            faces[direction * count + i] = (((i, offsets[0]), (j, offsets[1])), (y, -x))
    return faces


def limited_factors(field, fitted, faces):
    incidences = {i: [] for i in field}
    for ((i, offset_i), (j, offset_j)), _ in faces.values():
        incidences[i].append((j, offset_i))
        incidences[j].append((i, offset_j))

    factors = {}
    for i, incidences_i in incidences.items():
        assert len(incidences_i) == 4
        neighbors = [field[i], *(field[j] for j, _ in incidences_i)]
        low, high = min(neighbors), max(neighbors)
        deltas = [dot(fitted[i], offset) for _, offset in incidences_i]
        # Intersect the ray parameter intervals allowed by the four linear constraints.
        cutoffs = [Q(1)]
        for delta in deltas:
            if delta != 0:
                cutoffs.append(max((low - field[i]) / delta, (high - field[i]) / delta))
        phi = min(cutoffs)
        assert 0 <= phi <= 1
        assert all(low <= field[i] + phi * delta <= high for delta in deltas)
        factors[i] = phi
    return factors


def transfer(velocity, area, traces):
    speed = dot(velocity, area)
    return max(speed, 0) * traces[0] + min(speed, 0) * traces[1]


def advance(field, volumes, faces, traces, velocity, timestep):
    residual = dict.fromkeys(field, Q(0))
    for f, (((i, _), (j, _)), area) in faces.items():
        flux = transfer(velocity, area, traces[f])
        residual[i] += flux
        residual[j] -= flux
    return {i: field[i] - timestep * residual[i] / volumes[i] for i in field}


def nonlinear_fixture():
    polygons, centers, rows = grid(2, Q(1, 2))
    faces = face_records(polygons, centers, rows)
    field = dict(enumerate(map(Q, (1, 3, 2, 7))))
    volumes = {i: polygon_moments(p)[0] for i, p in enumerate(polygons)}
    fitted = {i: recover(centers, rows, field, i) for i in field}
    factors = limited_factors(field, fitted, faces)
    assert tuple(factors.values()) == (0, 1, Q(2, 5), 0)
    gradients = {i: scale(fitted[i], factors[i]) for i in field}
    traces = {f: trace(field, gradients, slots) for f, (slots, _) in faces.items()}
    assert traces[3] == traces[7] == (7, 1)
    assert traces[6] == (Q(9, 5), 1)
    velocity, dt = (1, -1), Q(1, 8)
    assert transfer(velocity, faces[3][1], traces[3]) == Q(21, 4)
    assert transfer(velocity, faces[7][1], traces[7]) == Q(-1, 2)
    for f in (3, 7):
        slots, area = faces[f]
        reversed_traces = trace(field, gradients, slots[::-1])
        assert reversed_traces == (1, 7)
        assert transfer(velocity, scale(area, -1), reversed_traces) == -transfer(velocity, area, traces[f])

    updated = advance(field, volumes, faces, traces, velocity, dt)
    assert tuple(updated.values()) == (Q(67, 40), Q(33, 8), Q(16, 5), 4)
    assert sum(volumes[i] * updated[i] for i in field) == sum(volumes[i] * field[i] for i in field) == Q(13, 4)

    zero = dict.fromkeys(field, (0, 0))
    zero_traces = {f: trace(field, zero, slots) for f, (slots, _) in faces.items()}
    first_order = {f: (field[i], field[j]) for f, (((i, _), (j, _)), _) in faces.items()}
    assert zero_traces == first_order
    assert tuple(advance(field, volumes, faces, zero_traces, velocity, dt).values()) == (
        2, Q(13, 4), Q(29, 8), Q(33, 8))

    c = lambda i: (i + 1) % 4
    e = lambda f: (f + 3) % 8
    moved_field = {c(i): value for i, value in field.items()}
    moved_volumes = {c(i): volume for i, volume in volumes.items()}
    moved_centers = {c(i): center for i, center in enumerate(centers)}
    moved_rows = {c(i): tuple((c(j), p) for j, p in row) for i, row in enumerate(rows)}
    moved_faces = {e(f): (tuple((c(i), o) for i, o in slots), area) for f, (slots, area) in faces.items()}
    moved_fit = {i: recover(moved_centers, moved_rows, moved_field, i) for i in moved_field}
    moved_factors = limited_factors(moved_field, moved_fit, moved_faces)
    assert moved_factors == {c(i): phi for i, phi in factors.items()}
    moved_grad = {i: scale(moved_fit[i], moved_factors[i]) for i in moved_field}
    moved_traces = {f: trace(moved_field, moved_grad, slots) for f, (slots, _) in moved_faces.items()}
    assert moved_traces == {e(f): pair for f, pair in traces.items()}
    assert advance(moved_field, moved_volumes, moved_faces, moved_traces, velocity, dt) == {
        c(i): value for i, value in updated.items()}


def affine_and_constant(shear, expected):
    n = 4
    polygons, centers, rows = grid(n, shear)
    faces = face_records(polygons, centers, rows)
    field = {i: 4 + dot((2, -3), x) for i, x in enumerate(centers)}
    fitted = {i: recover(centers, rows, field, i) for i in field}
    factors = limited_factors(field, fitted, faces)
    full_chart = [j * n + i for j in (1, 2) for i in (1, 2)]
    assert all(fitted[i] == (2, -3) and factors[i] == 1 for i in full_chart)
    gradients = {i: scale(fitted[i], factors[i]) for i in field}
    east, north = 5, 5 + n * n
    for f, value in zip((east, north), expected):
        slots, _ = faces[f]
        assert all(i in full_chart for i, _ in slots)
        assert trace(field, gradients, slots) == (value, value)

    constant = dict.fromkeys(field, Q(9))
    fitted = {i: recover(centers, rows, constant, i) for i in constant}
    assert all(g == (0, 0) for g in fitted.values())
    factors = limited_factors(constant, fitted, faces)
    assert all(phi == 1 for phi in factors.values())
    traces = {f: trace(constant, fitted, slots) for f, (slots, _) in faces.items()}
    assert all(pair == (9, 9) for pair in traces.values())
    volumes = {i: polygon_moments(p)[0] for i, p in enumerate(polygons)}
    assert advance(constant, volumes, faces, traces, (1, -1), Q(1, 8)) == constant


if __name__ == "__main__":
    nonlinear_fixture()
    affine_and_constant(Q(0), (Q(31, 8), Q(13, 4)))
    affine_and_constant(Q(1, 2), (Q(17, 4), Q(15, 4)))
    print("Periodic scalar MUSCL rational oracle passed")
