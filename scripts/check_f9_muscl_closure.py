"""Independently recover the bounded MUSCL auxiliary plans and raw samples."""

import copy
import hashlib
import json
import math
from fractions import Fraction as Q
from functools import partial
from itertools import product
from time import monotonic

from check_f8_installed import fields, indexed_mesh, line_mesh, patch
from check_f9_installed import canonical, close, decoded, digest_path, invoke
from f9_executed_keys import executed_keys


LIMITERS = ("none", "minmod", "mc", "superbee", "vanleer", "vanalbada", "barth-jespersen")
GEOMETRIES = ("line", "graded-square", "mixed-sheared")
CONTROL_ROWS = tuple(product(GEOMETRIES,LIMITERS,(None,"check","epo","blend"))) + (
    ("graded-square","vanleer","copy-owner"),
)


def moment(left, right, degree):
    return (right**(degree+1) - left**(degree+1)) / ((degree+1)*(right-left))


def moment_weights(widths):
    edges = [Q(0)]
    for width in widths:
        edges.append(edges[-1] + width)
    size = len(widths)
    matrix = [[moment(edges[j], edges[j+1], k) for j in range(size)]
              + [moment(-widths[0], Q(0), k)] for k in range(size)]
    for j in range(size):
        pivot = next(i for i in range(j, size) if matrix[i][j])
        matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        matrix[j] = [value/matrix[j][j] for value in matrix[j]]
        for k in range(size):
            if k != j:
                matrix[k] = [a-matrix[k][j]*b for a, b in zip(matrix[k], matrix[j], strict=True)]
    return [row[-1] for row in matrix]


def auxiliary_plans(widths, reported):
    count = min(3, len(widths))
    assert reported["configured_degree"] == 2 and reported["degree"] == count-1
    assert reported["coordinate"] == "inward-from-end"
    assert reported["selection"] == ("two-cell-direction" if count == 2 else "quadratic-moments")
    all_indices = list(range(len(widths)))
    plans = []
    for side, source in (("left", all_indices), ("right", all_indices[::-1])):
        indices = source[:count]
        selected = [widths[i] for i in indices]
        weights = moment_weights(selected)
        record = reported[side]
        if (record["source_indices"] != indices or list(map(Q, record["moment_weights"])) != weights
                or Q(record["width"]) != selected[0] or list(map(Q, record["interval"])) != [-selected[0], 0]):
            raise ValueError(f"{side}: auxiliary moment coefficient or geometry mismatch")
        plans.append((indices, weights))
    return plans


def line_geometry(run):
    if run["dimension"] == 1:
        return Q(0), [(list(range(len(run["initial_words"]))), list(map(Q, run["reference_volumes"])))]
    vertices = [[tuple(Q(decoded(word)) for word in point) for point in cell] for cell in run["mesh"]["vertices"]]
    origin, _, _, top = vertices[0]
    shear = (top[0]-origin[0])/(top[1]-origin[1])
    logical = [[(x-shear*y,y) for x,y in cell] for cell in vertices]
    coordinates = {(cell[0][0],cell[0][1]):i for i,cell in enumerate(logical)}
    xs,ys = [sorted({point[k] for cell in logical for point in cell}) for k in (0,1)]
    assert len(coordinates) == (len(xs)-1)*(len(ys)-1)
    return shear, [
        ([[coordinates[x,y] for x in xs[:-1]] for y in ys[:-1]], [b-a for a,b in zip(xs,xs[1:])]),
        ([[coordinates[x,y] for y in ys[:-1]] for x in xs[:-1]], [b-a for a,b in zip(ys,ys[1:])]),
    ]


def minmod(a, b):
    return math.copysign(min(abs(a), abs(b)), a) if a*b > 0 else 0.0


def slope(name, a, b):
    if name == "none":
        return (a+b)/2
    if name == "minmod":
        return minmod(a,b)
    if name == "mc":
        return minmod(minmod(2*a,2*b),(a+b)/2)
    if name == "superbee":
        return max((minmod(2*a,b),minmod(a,2*b)),key=abs)
    if a*b <= 0:
        return 0.0
    if name == "vanleer":
        return 2*a*b/(a+b)
    if name == "vanalbada":
        return a*b*(a+b)/(a*a+b*b)
    raise ValueError(f"unrecognized limiter {name}")


def local_samples(values, widths, plans):
    ghosts = [math.fsum(float(w)*values[i] for i,w in zip(indices,weights,strict=True))
              for indices,weights in plans]
    extended = [ghosts[0],*values,ghosts[1]]
    sizes = [widths[0],*widths,widths[-1]]
    for i, center in enumerate(values, start=1):
        half = float(sizes[i])/2
        left = float(sizes[i-1]+sizes[i])/2
        right = float(sizes[i]+sizes[i+1])/2
        yield (extended[i-1],center,extended[i+1],half,left,right)


def limited_offsets(center, neighbors, offsets):
    low,high = min(center,*neighbors),max(center,*neighbors)
    ratios = [min(1,(high-center)/delta if delta > 0 else (low-center)/delta) if delta else 1
              for delta in offsets]
    return [center+min(ratios)*delta for delta in offsets]


def expected_for_cell(method, samples, shear):
    if method != "barth-jespersen":
        result = []
        for before,center,after,half,left,right in samples:
            a = (center-before)*2*half/left
            b = (after-center)*2*half/right
            delta = slope(method,a,b)/2
            result.extend((center-delta,center+delta))
        return result
    horizontal = samples[0]
    before,center,after,half,_,distance = horizontal
    gradient_x = (after-center)/distance
    delta_x = gradient_x*half
    if len(samples) == 1:
        return limited_offsets(center,[before,after],[-delta_x,delta_x])
    prior,_,following,half_height,_,vertical_distance = samples[1]
    gradient_y = (following-center)/vertical_distance-float(shear)*gradient_x
    delta_y = (float(shear)*gradient_x+gradient_y)*half_height
    return limited_offsets(center,[before,after,prior,following],[-delta_x,delta_x,-delta_y,delta_y])


def check_closure(run):
    shear, geometry = line_geometry(run)
    if run["dimension"] == 1:
        indices, widths = geometry[0]
        geometry = [([indices], widths)]
    observed = run["muscl_closure"]
    assert [entry["axis"] for entry in observed] == ["columns", "rows"][:run["dimension"]]
    plans = [auxiliary_plans(widths,record) for (_,widths),record in zip(geometry,observed,strict=True)]
    visits = 0
    for step in run["steps"]:
        for stage in step["stages"]:
            if stage["kind"] != "forward":
                continue
            visits += 1
            means = list(zip(*(map(decoded,row) for row in stage["input_words"]),strict=True))
            prefix = "raw_" if "raw_column_samples" in stage else ""
            recorded = [stage[prefix+entry["axis"].removesuffix("s")+"_samples"] for entry in observed]
            for component, values in enumerate(means):
                directions = []
                for (indices,widths),plan in zip(geometry,plans,strict=True):
                    samples = {}
                    for line in indices:
                        local = local_samples([values[i] for i in line],widths,plan)
                        samples.update(zip(line,local,strict=True))
                    directions.append(samples)
                for cell in range(len(values)):
                    prediction = expected_for_cell(run["limiter"],[by_cell[cell] for by_cell in directions],shear)
                    for axis, per_cell in enumerate(recorded):
                        group, = per_cell[cell]
                        assert group["middle_words"] is None
                        close(decoded(group["left_words"][component]),prediction[2*axis],"raw left MUSCL sample")
                        close(decoded(group["right_words"][component]),prediction[2*axis+1],"raw right MUSCL sample")
    assert visits


def name_for(geometry, limiter, mode):
    return f"f9-muscl-closure-{geometry}-{limiter}-{mode or 'raw'}"


def closure_case(geometry, limiter, mode):
    dimension = 1 if geometry == "line" else 2
    if geometry == "line":
        mesh = line_mesh({"cells":4,"domain":("0","1")})
        mesh["grading"] = {"kind":"widths","values":[1/8,3/8,1/4,1/4]}
    elif geometry == "graded-square":
        from f9_temporal_graded_contact import graded_case
        mesh = graded_case("muscl","epo",256,True)["mesh"]
    else:
        mesh = indexed_mesh((2,4),(("0","1"),("0","1")),shear="1/4")
    density = "1+x/32+x^2/64" + ("+y/64+y^2/128" if dimension == 2 else "")
    primitive = fields(density,1,[1/4]*dimension)
    names = ("west","east") if dimension == 1 else ("west","east","south","north")
    boundary = {"kind":"euler-physical-v2","patches":[patch(n,"far-field",primitive) for n in names]}
    scheme = {"reconstruction":"muscl","limiter":limiter}
    if mode == "copy-owner":
        boundary = {"kind":"copy-owner"}
        for face in mesh["boundaries"]:
            del face["center"]
    elif mode:
        scheme["correction"] = mode
    return {"schema_version":dimension,"model":{"name":"euler","gamma":1.5},"mesh":mesh,
            "initial_condition":{"fields":primitive},"boundary_condition":boundary,
            "scheme":scheme,"time":{"policy":"fixed","integrator":"fe","steps":1,"dt":1/4096,"cfl_max":1/8},
            "evidence":{"kind":"f9-stage-v1"}}


def stage_cases(cases):
    from check_f9_periodic_first_order import GRADINGS

    for row in CONTROL_ROWS:
        (cases/f"{name_for(*row)}.json").write_bytes(canonical(closure_case(*row)))
    case = json.loads((cases/"f9-periodic-line.json").read_bytes())
    case["description"] = "Periodic geometric Barth–Jespersen on a checked line mesh."
    case["time"]["integrator"] = "fe"
    for geometry, mode in product(GRADINGS, (None, "check", "epo", "blend")):
        case["mesh"]["grading"] = GRADINGS[geometry]
        case["scheme"] = {"reconstruction": "muscl", "limiter": "barth-jespersen"}
        if mode:
            case["scheme"]["correction"] = mode
        name = f"f9-barth-jespersen-{geometry}-{mode or 'raw'}"
        (cases/f"{name}.json").write_bytes(canonical(case))


def check_periodic_barth_jespersen(install, target):
    from check_f9_periodic_first_order import GRADINGS

    binary = install/"bin/fv1d"
    cases = install/"share/cfdlean/f9"
    for geometry, mode in product(GRADINGS, (None, "check", "epo", "blend")):
        name = f"f9-barth-jespersen-{geometry}-{mode or 'raw'}"
        case_path = cases/f"{name}.json"
        config = json.loads(case_path.read_bytes())
        work = target/name
        work.mkdir(parents=True)
        command = partial(invoke, binary, work, deadline=monotonic()+600)
        output = work/"run"
        assert command(case_path, "--output", output)["status"] == "complete"
        assert command(case_path, "--f9-verify", output)["status"] == "verified"
        trace = json.loads((output/"f9-trace.json").read_bytes())
        run = trace["run"]
        widths = list(map(Q, run["reference_volumes"]))
        expected_widths = config["mesh"]["grading"].get("values", [1/8] * 8)
        assert widths == expected_widths and run["sampled_reference"]["time_word"] == run["t_final_word"]
        stage, = run["steps"][0]["stages"]
        means = list(zip(*(map(decoded, row) for row in stage["input_words"]), strict=True))
        samples = stage.get("raw_column_samples", stage["column_samples"])
        changed = False
        for i, groups in enumerate(samples):
            group, = groups
            previous, following = (i-1) % len(widths), (i+1) % len(widths)
            half = float(widths[i])/2
            distance = float(widths[i]+widths[following])/2
            for component, values in enumerate(means):
                cell = (values[previous], values[i], values[following], half, None, distance)
                expected = expected_for_cell("barth-jespersen", [cell], 0)
                for side, value in zip(("left", "right"), expected, strict=True):
                    close(decoded(group[f"{side}_words"][component]), value, "raw periodic Barth–Jespersen sample")
                    changed |= value != values[i]
        assert changed
        controls = ["nonconstant-geometric-limiter"]
        if geometry == "periodic-line-graded" and mode is None:
            config_invalid = copy.deepcopy(config)
            config_invalid["mesh"]["grading"]["values"][0] = 0
            invalid = work/"invalid-width.json"
            invalid.write_bytes(canonical(config_invalid))
            refusal = command(invalid, "--output", work/"invalid", status=2)
            assert "positive" in refusal["reason"] and not (work/"invalid/f9-trace.json").exists()
            controls.append("zero-width-refused")
        receipt = {"case": name, "case_sha256": digest_path(case_path), "executable_sha256": digest_path(binary),
                   "trace_sha256": trace["trace_sha256"], "status": "verified",
                   "executed_selectors": executed_keys(config, trace, decoded), "checked_controls": controls}
        (work/"receipt.json").write_bytes(canonical(receipt))


def check_install(install, target):
    check_periodic_barth_jespersen(install, target)
    for row in CONTROL_ROWS:
        geometry, limiter, mode = row
        name = name_for(*row)
        work = target / name
        work.mkdir(parents=True)
        binary = install / "bin" / ("fv1d" if geometry == "line" else "fv2d")
        case = install / "share/cfdlean/f9" / f"{name}.json"
        command = partial(invoke,binary,work,deadline=monotonic()+600)
        output = work / "run"
        assert command(case,"--output",output)["status"] == "complete"
        assert command(case,"--f9-verify",output)["status"] == "verified"
        native = output/"f9-trace.json"
        original = native.read_bytes()
        trace = json.loads(original)
        check_closure(trace["run"])
        checked = ["mean-and-face-polynomial"]
        if geometry == "line" and limiter == "vanleer" and not mode:
            checked.append("changed-trace-word")
            mutant = copy.deepcopy(trace)
            mutant["run"]["muscl_closure"][0]["right"]["moment_weights"][0] = "0"
            mutant["trace_sha256"] = hashlib.sha256(canonical(mutant["run"])).hexdigest()
            try:
                check_closure(mutant["run"])
            except ValueError as error:
                assert "coefficient or geometry mismatch" in str(error)
            else:
                raise ValueError("the independent oracle accepted an altered coefficient")
            try:
                native.write_bytes(canonical(mutant))
                refusal = command(case,"--f9-verify",output,status=2)
                assert refusal["reason"] == "f9-stage-ledger-mismatch"
            finally:
                native.write_bytes(original)
        receipt = {"case":name,"case_sha256":digest_path(case),"executable_sha256":digest_path(binary),
                   "trace_sha256":trace["trace_sha256"],"status":"verified",
                   "executed_selectors":executed_keys(json.loads(case.read_bytes()),trace,decoded),
                   "checked_controls":checked}
        (work/"receipt.json").write_bytes(canonical(receipt))

    refused = target/"muscl-closure-refusals"
    refused.mkdir()
    for dimension, geometry in ((1,"line"),(2,"mixed-sheared")):
        case = closure_case(geometry,"vanleer",None)
        case["mesh"] = (line_mesh({"domain":("0","1"),"cells":1}) if dimension == 1
                        else indexed_mesh((1,4),(("0","1"),("0","1")),shear="1/4"))
        path = refused/f"insufficient-{dimension}.json"
        path.write_bytes(canonical(case))
        record = invoke(install/"bin"/f"fv{dimension}d",refused,path,"--output",refused/"run",status=2)
        assert record["reason"] == "invalid-bounded-muscl-line"
        assert not (refused/"run/f9-trace.json").exists()
        (refused/f"insufficient-{dimension}-receipt.json").write_bytes(canonical(record))
