"""Recover F9 selector tuples from a case and a successful native replay."""

from fractions import Fraction


def indexed_shape(native_vertices, decode_word):
    cells = [[tuple(Fraction(decode_word(word)) for word in vertex) for vertex in vertices]
             for vertices in native_vertices]
    arities = {len(cell) for cell in cells}
    if arities == {3}:
        return "triangular", "triangle"
    if len(arities) > 1:
        return "mixed", "mixed-polygon"
    if arities != {4}:
        return "nonaffine", "nonaffine-polygon"
    x, y = cells[0][0]
    a, b = (cells[0][1][0] - x, cells[0][1][1] - y)
    c, d = (cells[0][-1][0] - x, cells[0][-1][1] - y)
    determinant = a*d - b*c
    if determinant == 0:
        return "nonaffine", "nonaffine-polygon"
    boxes = set()
    axes = set(), set()
    for vertices in cells:
        chart = {(((u-x)*d - (v-y)*c) / determinant, (a*(v-y) - b*(u-x)) / determinant)
                 for u, v in vertices}
        us, vs = map(set, zip(*chart, strict=True))
        if len(us) != 2 or len(vs) != 2 or len(chart) != 4:
            return "nonaffine", "nonaffine-polygon"
        box = tuple(sorted(us)), tuple(sorted(vs))
        boxes.add(box)
        for axis, pair in zip(axes, box, strict=True):
            axis.update(pair)
    expected = [set(zip(values, values[1:])) for values in map(sorted, axes)]
    if len(boxes) != len(cells) or any(u not in expected[0] or v not in expected[1] for u, v in boxes):
        return "nonaffine", "nonaffine-polygon"
    if len(boxes) != len(expected[0]) * len(expected[1]):
        return "nonaffine", "nonaffine-polygon"
    if (b == 0 and c == 0) or (a == 0 and d == 0):
        return "rectangular", "rectangle"
    return "sheared", "sheared-quad"


def executed_keys(case, replayed, decode_word):
    run = replayed["run"]
    if replayed["kind"] != "f9-stage-v1" or run["dimension"] != case["schema_version"]:
        raise ValueError("case and replay do not select a supported F9 stage profile")
    periodic = run.get("boundary_mode") == "periodic"
    mesh = run["mesh"]
    if run["dimension"] == 1:
        shape = "segment"
        geometry = "periodic-line" if periodic else "bounded-1d"
        grading = case["mesh"].get("grading", {}).get("kind", "uniform")
        if grading != "uniform":
            if len(set(run["reference_volumes"])) > 1:
                geometry += "-graded"
            elif periodic:
                geometry += "-equal-widths"
    elif periodic:
        sheared = any(all(decode_word(word) != 0 for word in face["area_words"]) for face in mesh["inside"])
        geometry, shape = ("periodic-sheared", "sheared-quad") if sheared else ("periodic-cartesian", "rectangle")
    else:
        suffix, shape = indexed_shape(mesh["vertices"], decode_word)
        prefix = "indexed-copy-owner" if case["boundary_condition"]["kind"] == "copy-owner" else "indexed"
        geometry = f"{prefix}-{suffix}"

    scheme = case["scheme"]
    reconstruction = scheme["reconstruction"]
    limiter = scheme.get("limiter", "none") if reconstruction == "muscl" else None
    correction = scheme.get("correction", scheme.get("invariant_domain", {}).get("mode", "none"))
    speed = scheme.get("rusanov_speed", "legacy-endpoints")
    integrator = case["time"]["integrator"]
    native_integrator = "forward-euler" if integrator == "fe" else integrator
    expected = (reconstruction, limiter, correction, speed, native_integrator)
    observed = tuple(run[key] for key in ("reconstruction", "limiter", "correction", "speed", "integrator"))
    if observed != expected:
        raise ValueError(f"executed stage selection {observed} differs from requested selection {expected}")
    schedule = run["schedule"]
    time = case["time"]
    if "dt" in time and schedule["kind"] == "prescribed" and schedule["count"] == time["steps"]:
        schedule_key = "fixed-dt"
    elif schedule["kind"] == time["policy"] == "fixed":
        schedule_key = "cfl-fixed-steps" if "steps" in time else "cfl-fixed-final"
    elif schedule["kind"] == time["policy"] == "adaptive":
        schedule_key = "cfl-adaptive-final"
    else:
        raise ValueError("executed stage schedule differs from the case")

    branches = set()
    for step in run["steps"]:
        for stage in step["stages"]:
            if stage["kind"] != "forward":
                continue
            if periodic and stage["interior"] and not stage["boundary"]:
                branches.add("periodic")
            for face in stage["boundary"]:
                branches.update(node["realized"]["branch"] for node in face["nodes"])
    if not branches:
        raise ValueError("the replay contains no exercised face branch")
    correction_key = "legacy" if correction == "none" else correction
    speed_key = "legacy" if speed == "legacy-endpoints" else speed
    return sorted(".".join(("euler", geometry, shape, branch, "rusanov", reconstruction, limiter or "na",
                            correction_key, speed_key, integrator, schedule_key, replayed["kind"]))
                  for branch in branches)
