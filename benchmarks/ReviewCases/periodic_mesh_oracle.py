"""Independent exact controls for the periodic mesh proposal."""

from fractions import Fraction as Q


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def scale(a, k):
    return a[0] * k, a[1] * k


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def edges(vertices):
    return zip(vertices, vertices[1:] + vertices[:1])


def polygon_moments(vertices):
    """Return positive area and centroid from the oriented polygon moments."""
    double_area = Q(0)
    moment = (Q(0), Q(0))
    for a, b in edges(vertices):
        weight = cross(a, b)
        double_area += weight
        moment = add(moment, scale(add(a, b), weight))
    return double_area / 2, scale(moment, 1 / (3 * double_area))


def check(n, shear):
    def cell(i, j):
        return i + n * j

    def vertex(i, j):
        return (i + shear * j) / n, Q(j, n)

    polygons = [
        [vertex(i, j), vertex(i + 1, j), vertex(i + 1, j + 1), vertex(i, j + 1)]
        for j in range(n) for i in range(n)
    ]
    measures, centers = zip(*(polygon_moments(p) for p in polygons))
    q = Q(1, n)
    assert measures == (q * q,) * (n * n)
    for j in range(n):
        for i in range(n):
            assert centers[cell(i, j)] == (q * (i + Q(1, 2) + shear * (j + Q(1, 2))),
                                           q * (j + Q(1, 2)))

    # Use physical edge lengths from the polygon, then compare the proposed closed form.
    h2 = max(sum(x * x for x in sub(b, a)) for a, b in edges(polygons[0]))
    assert h2 == q * q * (1 + shear * shear)
    faces = []
    displacements = []
    closure = [(0, 0)] * (n * n)
    for axis in range(2):
        lifted_offsets = []
        for k, polygon in enumerate(polygons):
            i, j = k % n, k // n
            if axis == 0:
                a, b = polygon[1:3]
                head = cell((i + 1) % n, j)
                seam_shift = (Q((i + 1) // n), 0)
                neighbor_edge = [polygons[head][0], polygons[head][3]]
                expected = (q, 0)
                expected_area = (q, -shear * q)
                face_point = (q * (i + 1 + shear * (j + Q(1, 2))), q * (j + Q(1, 2)))
            else:
                a, b = polygon[2:4]
                head = cell(i, (j + 1) % n)
                seam_shift = scale((shear, 1), (j + 1) // n)
                neighbor_edge = [polygons[head][1], polygons[head][0]]
                expected = (shear * q, q)
                expected_area = (0, q)
                face_point = (q * (i + Q(1, 2) + shear * (j + 1)), q * (j + 1))

            assert k != head
            assert [add(p, seam_shift) for p in neighbor_edge] == [a, b]
            center_head = add(centers[head], seam_shift)
            displacement = sub(center_head, centers[k])
            assert displacement == expected
            if seam_shift != (0, 0):
                assert sub(centers[head], centers[k]) != expected
            midpoint = scale(add(a, b), Q(1, 2))
            tx, ty = sub(b, a)
            area = (ty, -tx)
            assert area == expected_area
            assert midpoint == face_point
            assert sub(midpoint, centers[k]) == scale(displacement, Q(1, 2))
            assert sub(midpoint, center_head) == scale(displacement, -Q(1, 2))
            face_id = axis * n * n + k
            assert face_id == len(faces)
            faces.append((k, head, midpoint, area))
            lifted_offsets.append(displacement)
            closure[k] = add(closure[k], area)
            closure[head] = sub(closure[head], area)
        displacements.append(lifted_offsets)

    assert len(faces) == 2 * n * n
    assert closure == [(0, 0)] * (n * n)
    assert [cross(d, e) for d, e in zip(*displacements)] == [q * q] * (n * n)

    if n == 2 and shear == Q(1, 2):
        assert centers[3] == (Q(9, 8), Q(3, 4))
        assert faces[3] == (3, 2, (Q(11, 8), Q(3, 4)), (Q(1, 2), -Q(1, 4)))
        assert faces[7] == (3, 1, (Q(5, 4), 1), (0, Q(1, 2)))
        assert h2 == Q(5, 16)


if __name__ == "__main__":
    for n in (2, 3, 4):
        for shear in (Q(0), Q(1, 2), -Q(1, 2), Q(1)):
            check(n, shear)
    print("Periodic mesh oracle passed on Cartesian and sheared N=2,3,4 grids")
