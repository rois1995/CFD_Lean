"""Independently verify the raw and normalized incidences of a replayed tensor mesh."""

from fractions import Fraction
from itertools import product
from math import sqrt

from f9_executed_keys import executed_keys, indexed_shape


def vertices_of(case):
    return [tuple(tuple(map(Fraction, point)) for point in cell["vertices"])
            for cell in case["mesh"]["cells"]]


def edge_at(vertices, location):
    cell, side = location["cell"], location["side"]
    corners = vertices[cell]
    return corners[side], corners[(side + 1) % 4]


def edge_area(edge):
    left, right = edge
    return right[1] - left[1], left[0] - right[0]


def validate_geometry(case, replayed, decode):
    run = replayed["run"]
    mesh = run["mesh"]
    witness = mesh["tensor_geometry"]
    raw = vertices_of(case)
    words = lambda pairs: tuple(tuple(Fraction(decode(w)) for w in point) for point in pairs)
    assert [words(pairs) for pairs in mesh["vertices"]] == raw
    frame = witness["frame"]
    if frame is None:
        determinant = 1

        def point(x):
            return x

        def area(x):
            return x
    else:
        o, (a, c), (b, d) = (tuple(map(Fraction, frame[name])) for name in ("origin", "column", "row"))
        determinant = a*d-b*c
        assert determinant > 0 and determinant == Fraction(frame["determinant"])

        def point(x):
            u, v = (s-t for s, t in zip(x, o, strict=True))
            return (d*u-b*v)/determinant, (a*v-c*u)/determinant

        def area(x):
            u, v = x
            return (a*u+c*v)/determinant, (b*u+d*v)/determinant
    shear = Fraction(witness["chart_shear"])
    x, y = [list(map(Fraction, witness[k])) for k in ("logical_columns", "logical_rows")]
    boxes = []
    offsets = witness["corner_offsets"]
    for raw_cell, offset in zip(raw, offsets, strict=True):
        assert offset in range(4)
        aligned = raw_cell[offset:] + raw_cell[:offset]
        logical = [(s - shear*t, t) for s, t in map(point, aligned)]
        (left, bottom), (right, b1), (r1, top), (l1, t1) = logical
        assert (right, bottom, left, top) == (r1, b1, l1, t1) and left < right and bottom < top
        boxes.append(((left, right), (bottom, top)))
    assert len(set(boxes)) == len(boxes)
    assert set(boxes) == set(product(zip(x, x[1:]), zip(y, y[1:])))
    for index, (physical, logical) in enumerate(zip(mesh["volumes"], witness["logical_volumes"], strict=True)):
        (left, right), (bottom, top) = boxes[index]
        assert Fraction(decode(physical))/determinant == Fraction(logical) == (right-left)*(top-bottom)
    used = set()
    for group in ("interior", "boundary"):
        actual = mesh["inside" if group == "interior" else "outside"]
        for index, (declared, saved) in enumerate(zip(actual, witness[group], strict=True)):
            assert saved["face"] == index
            source = tuple(Fraction(decode(w)) for w in declared["area_words"])
            assert tuple(map(Fraction, saved["logical_area"])) == area(source)
            left = edge_at(raw, saved["owner"])
            assert saved["owner"]["cell"] == declared["owner"]
            assert edge_area(left) == source
            if group == "interior":
                assert saved["neighbor"]["cell"] == declared["neighbour"]
                assert edge_at(raw, saved["neighbor"]) == left[::-1]
            else:
                assert saved["patch"] == declared["patch"]
                midpoint = tuple((a+b)/2 for a, b in zip(*left, strict=True))
                assert point(midpoint) == tuple(map(Fraction, saved["logical_midpoint"]))
                assert tuple(Fraction(decode(w)) for w in declared["sample_words"]) == midpoint
            for key in ("owner", "neighbor") if group == "interior" else ("owner",):
                site = saved[key]
                cell, side = site["cell"], site["side"]
                assert (cell, side) not in used
                used.add((cell, side))
                assert site["reverse_transverse_nodes"] == ((side - offsets[cell]) % 4 >= 2)
    assert used == set(product(range(len(raw)), range(4)))
    abscissa = {1:(0,), 3:(-sqrt(3/5)/2, 0, sqrt(3/5)/2)}
    for step in run["steps"]:
        for stage in step["stages"]:
            if stage["kind"] != "forward":
                continue
            for group in ("interior", "boundary"):
                for face, entry in zip(stage[group], witness[group], strict=True):
                    assert face["face"] == entry["face"]
                    incidence = entry["owner"]
                    edge = edge_at(raw, incidence)
                    if incidence["reverse_transverse_nodes"]:
                        edge = edge[::-1]
                    for node, z in zip(face["nodes"], abscissa[len(face["nodes"])], strict=True):
                        for actual, l, r in zip(node["point_words"], *edge, strict=True):
                            expect = (float(l+r)/2) + z*float(r-l)
                            assert abs(decode(actual)-expect) <= 2**-44 * (1+abs(expect))
    return witness


def variant_selectors(variant, companion, case, replayed, decode):
    """Use checked companion geometry and genuine execution for the remaining axes."""
    base, spacing, form, cycle = variant.split(".")
    companion_raw = vertices_of(companion)
    shape = indexed_shape(companion_raw, Fraction)
    assert shape[0] == base
    shear = Fraction(1,4) if base == "sheared" else Fraction(0)
    coordinates = {(x-shear*y,y) for cell in companion_raw for x,y in cell}
    for axis in (0,1):
        edges = sorted({q[axis] for q in coordinates})
        widths = {r-l for l,r in zip(edges, edges[1:])}
        assert (len(widths)==1) == (spacing=="uniform")
    matrix = {"identity": ((1, 0), (0, 1)), "quarter-turn": ((0, -1), (1, 0)),
              "oblique": ((Fraction(3, 4), -1), (1, Fraction(3, 4)))}[form]
    target = vertices_of(case)
    for i, (canonical, observed) in enumerate(zip(companion_raw, target, strict=True)):
        mapped = tuple(tuple(a*x+b*y for a, b in matrix) for x, y in canonical)
        offset = i % 4 if cycle == "cyclic" else 0
        assert observed == mapped[offset:] + mapped[:offset]
    validate_geometry(case, replayed, decode)
    prefix = "indexed-copy-owner" if case["boundary_condition"]["kind"] == "copy-owner" else "indexed"
    for selector in executed_keys(case, replayed, decode):
        axes = selector.split(".")
        axes[1:3] = [f"{prefix}-{shape[0]}", shape[1]]
        yield variant + "|" + ".".join(axes)
