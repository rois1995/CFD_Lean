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


def ordered_geometry(case, mesh, raw, decode):
    """Derive checking data for the legacy ordered-quad report profile."""
    for q in raw:
        (a, y), (b, y1), (c, y2), (d, y3) = q
        if not (a < b and y == y1 and y1 < y2 and y2 == y3 and c-d == b-a):
            raise ValueError("the ordered quadrilateral report requires a native tensor witness")
    (x, y), _, _, (top_x, top_y) = raw[0]
    shear = (top_x-x)/(top_y-y)
    columns = sorted({u-shear*v for q in raw for u, v in q})
    rows = sorted({v for q in raw for _, v in q})

    def location(cell, normal):
        side, = [j for j in range(4) if edge_area(edge_at(raw, {"cell": cell, "side": j})) == normal]
        return {"cell": cell, "side": side, "reverse_transverse_nodes": side >= 2}

    def face_data(group, raw_faces):
        records = []
        for i, (face, source) in enumerate(zip(mesh[group], raw_faces, strict=True)):
            normal = tuple(Fraction(decode(word)) for word in face["area_words"])
            assert normal == tuple(map(Fraction, source["area"]))
            assert face["owner"] == source["owner"]
            owner = location(face["owner"], normal)
            entry = {"face": i, "owner": owner, "logical_area": normal}
            if group == "inside":
                assert face["neighbour"] == source["neighbour"]
                entry["neighbor"] = location(face["neighbour"], tuple(-v for v in normal))
            else:
                patch = "copy-owner" if case["boundary_condition"]["kind"] == "copy-owner" else source["name"]
                assert face["patch"] == patch
                midpoint = tuple((l+r)/2 for l, r in zip(*edge_at(raw, owner), strict=True))
                if "center" in source:
                    assert midpoint == tuple(map(Fraction, source["center"]))
                entry.update(patch=patch, logical_midpoint=midpoint)
            records.append(entry)
        return records

    return {"frame": None, "corner_offsets": [0]*len(raw), "chart_shear": shear,
            "logical_columns": columns, "logical_rows": rows,
            "logical_volumes": [Fraction(cell["volume"]) for cell in case["mesh"]["cells"]],
            "interior": face_data("inside", case["mesh"]["faces"]),
            "boundary": face_data("outside", case["mesh"]["boundaries"])}


def validate_geometry(case, replayed, decode):
    run = replayed["run"]
    mesh = run["mesh"]
    raw = vertices_of(case)
    witness = mesh["tensor_geometry"] if "tensor_geometry" in mesh else ordered_geometry(case, mesh, raw, decode)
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


def validate_first_order_geometry(variant, companion, case, run, decode):
    """Check transformed geometry even when the native route selects polygons."""
    from f9_affine_campaign import FRAMES

    base,spacing,frame,cycle = variant.split(".")
    source = vertices_of(companion)
    assert indexed_shape(source,Fraction)[0] == base
    shear = Fraction(1,4) if base=="sheared" else 0
    for axis in (0,1):
        coordinates = sorted({(x-shear*y,y)[axis] for corners in source for x,y in corners})
        assert (len({r-l for l,r in zip(coordinates,coordinates[1:])})==1)==(spacing=="uniform")

    (a,b),(c,d) = FRAMES[frame]
    determinant = a*d-b*c
    point = lambda x,y: (a*x+b*y,c*x+d*y)
    area = lambda x,y: (d*x-c*y,a*y-b*x)
    words = lambda u: tuple(Fraction(decode(w)) for w in u)
    mesh = run["mesh"]
    actual = [tuple(map(words,corners)) for corners in mesh["vertices"]]
    assert actual==vertices_of(case)
    for i,corners in enumerate(source):
        shift = i%4 if cycle=="cyclic" else 0
        correct = tuple(point(*u) for u in corners)
        assert actual[i]==correct[shift:]+correct[:shift]
        centre = tuple(sum(axis)/4 for axis in zip(*correct))
        assert words(mesh["centres"][i])==centre
        assert Fraction(decode(mesh["volumes"][i]))==determinant*Fraction(companion["mesh"]["cells"][i]["volume"])

    copy_owner = case["boundary_condition"]["kind"] == "copy-owner"
    used = set()
    for key,field in (("inside","faces"),("outside","boundaries")):
        originals = companion["mesh"][field]
        configs = case["mesh"][field]
        for original,config,seen in zip(originals,configs,mesh[key],strict=True):
            oriented = words(seen["area_words"])
            assert oriented==tuple(map(Fraction,config["area"]))==area(*map(Fraction,original["area"]))
            owners = [(seen["owner"],oriented)]
            assert seen["owner"]==config["owner"]==original["owner"]
            if key=="inside":
                assert seen["neighbour"]==config["neighbour"]==original["neighbour"]
                owners.append((seen["neighbour"],tuple(-v for v in oriented)))
            else:
                assert config["name"] == original["name"]
                expected_patch = "copy-owner" if copy_owner else config["name"]
                assert seen["patch"] == expected_patch
            for cell,normal in owners:
                edge, = [j for j in range(4) if edge_area(edge_at(actual,{"cell":cell,"side":j}))==normal]
                assert (cell,edge) not in used
                used.add((cell,edge))
                if key=="outside":
                    endpoints = edge_at(actual,{"cell":cell,"side":edge})
                    midpoint = tuple((u+v)/2 for u,v in zip(*endpoints,strict=True))
                    assert words(seen["sample_words"])==midpoint
    assert used==set(product(range(len(source)),range(4)))
    if "tensor_geometry" in mesh:
        validate_geometry(case,{"run":run},decode)
    return base
