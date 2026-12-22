"""Exercise the shared reconstructed Euler routes on installed periodic meshes."""

from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from functools import partial
from itertools import accumulate, islice, product
import json
import re
from time import monotonic

from check_f8_installed import word
from check_f9_blend import inspect as inspect_blend
from check_f9_epo import inspect as inspect_epo
from check_f9_installed import ROOT, TOL, canonical, check_samples, close, decoded, digest_path, invoke
from check_f9_muscl_closure import expected_for_cell
from check_f9_reconstruction_blend import check_trace as inspect_reconstruction_blend
from check_f9_periodic_first_order import GRADINGS, PLANAR
from check_f9_schedule_routes import LABELS, SCHEDULES, check_clocks
from check_f9_speed_routes import POLICIES, check_stage
from f9_executed_keys import executed_keys
from fv1d_reference import weno


GROUPS = {geometry: (geometry, LABELS) for geometry in GRADINGS} | {
    f"{geometry}-{tableau}": (geometry, (tableau,)) for geometry, tableau in product(PLANAR, LABELS)
}


def rows(geometries, tableaux=LABELS):
    schema = (ROOT/"CaseFile/Schema.lean").read_text()
    limiters, = re.findall(r'^def limiters : List String := \[([^\]]+)\]', schema, re.M)
    orders = [("muscl", limiter) for limiter in re.findall(r'"([^"]+)"', limiters)]
    orders.append(("weno-js5", "na"))
    return product(geometries, orders, ("legacy", "check", "epo", "blend", "blend-reconstruction"), POLICIES, tableaux, SCHEDULES)


SHEARED_SSPRK3 = "periodic-sheared-ssprk3"
SHEARED_SSPRK3_SHARDS = {f"{SHEARED_SSPRK3}-{slot}": slot for slot in range(2)}


def group_selection(group):
    canonical_group = SHEARED_SSPRK3 if group in SHEARED_SSPRK3_SHARDS else group
    geometry, tableaux = GROUPS[canonical_group]
    cases = rows((geometry,), tableaux)
    if group not in SHEARED_SSPRK3_SHARDS:
        return geometry, cases
    selected = tuple(islice(cases, SHEARED_SSPRK3_SHARDS[group], None, len(SHEARED_SSPRK3_SHARDS)))
    if len(selected) != 320:
        raise ValueError(f"{group}: expected 320 frozen cases, found {len(selected)}")
    return geometry, selected


def name_for(geometry, order, correction, speed, integrator, schedule):
    return "-".join(("f9-reconstructed", geometry, *order, correction, speed, integrator, schedule))


def stage_cases(cases):
    line = json.loads((cases/"f9-periodic-line.json").read_bytes())
    plane = json.loads((cases/"f9-periodic-affine.json").read_bytes())
    for base in (line, plane):
        base["description"] = "Periodic Euler with nonconstant density and pressure."
        del base["exact_solution"]
    line["initial_condition"]["pressure"] = "1+cos(2*pi*x)/64"
    for row in rows((*GRADINGS, *PLANAR)):
        geometry, (method, limiter), correction, speed, integrator, schedule = row
        if geometry in GRADINGS:
            base = line
            base["mesh"]["grading"] = GRADINGS[geometry]
        else:
            base = plane
            shear, _, phase = PLANAR[geometry]
            base["mesh"].update(shear=shear, cells=5)
            base["initial_condition"]["density"] = f"1+sin(2*pi*({phase}))/16"
            base["initial_condition"]["pressure"] = f"1+cos(2*pi*({phase}))/64"
        base["scheme"] = {"reconstruction": method}
        if limiter != "na":
            base["scheme"]["limiter"] = limiter
        if correction != "legacy":
            base["scheme"]["correction"] = correction
        if speed != "legacy":
            base["scheme"]["rusanov_speed"] = speed
        base["time"] = SCHEDULES[schedule] | {"integrator": integrator, "cfl_max": 1/8}
        (cases/f"{name_for(*row)}.json").write_bytes(canonical(base))

    for key, config in line_provider_cases(cases):
        (cases/f"f9-line-provider-{key}.json").write_bytes(canonical(config))


LINE_PROVIDERS = {
    "periodic-line": (GRADINGS["periodic-line"],),
    "periodic-line-equal-widths": (
        {"kind":"geometric","ratio":1}, {"kind":"map","expression":"xi"}, GRADINGS["periodic-line-equal-widths"]),
    "periodic-line-graded": (
        {"kind":"geometric","ratio":2}, {"kind":"map","expression":"xi+xi*(1-xi)/2"}, GRADINGS["periodic-line-graded"]),
}
LINE_PROFILES = ("f9-stage-v1", "f9-stage-compact-v1")
INVALID_GRADING = {
    "uniform": ({"kind":"uniform","ratio":1}, "$.mesh.grading.ratio: unknown key"),
    "geometric": ({"kind":"geometric","ratio":0}, "$.mesh.grading.ratio:"),
    "map": ({"kind":"map","expression":"xi+1"}, "$.mesh.grading.expression: g(0) must be 0"),
    "widths": ({"kind":"widths","values":[1]}, "$.mesh.grading.values: expected one width per cell"),
}


def line_provider_cases(cases):
    prototype = (cases/"f9-periodic-line.json").read_bytes()
    for geometry, gradings in LINE_PROVIDERS.items():
        for grading, method, profile in product(gradings, ("first-order","muscl","weno-js5"), LINE_PROFILES):
            config = json.loads(prototype)
            config.pop("exact_solution", None)
            config["initial_condition"]["pressure"] = "1+cos(2*pi*x)/64"
            config["mesh"]["grading"] = grading
            config["scheme"] = {"reconstruction":method}
            if method == "muscl":
                config["scheme"]["limiter"] = "vanleer"
            config["time"] = {"integrator":"fe","policy":"fixed","dt":1/4096,"steps":1,"cfl_max":1/8}
            config["evidence"] = {"kind":profile}
            key = f"{geometry}.{grading['kind']}.{method}.{profile}"
            yield key, config


def expected_widths(grading, n):
    kind = grading["kind"]
    if kind == "uniform":
        return [Fraction(1,n)]*n
    if kind == "widths":
        return list(map(Fraction,grading["values"]))
    if kind == "geometric":
        terms = [Fraction(grading["ratio"])**i for i in range(n)]
        return [term/sum(terms) for term in terms]
    coordinates = [Fraction(i,n) for i in range(n+1)]
    if grading["expression"] == "xi+xi*(1-xi)/2":
        coordinates = [x+x*(1-x)/2 for x in coordinates]
    return [b-a for a,b in zip(coordinates,coordinates[1:])]


def inspect_line_provider(key, config, trace, ordinary=None, expanded=None):
    from check_f9_compact import digest, projected_steps

    body = trace["run"]
    geometry, kind, method, profile = key.split(".")
    grading = config["mesh"]["grading"]
    assert trace["kind"] == profile and trace["trace_sha256"] == digest(body)
    assert body["boundary_mode"] == "periodic" and body["dimension"] == 1
    assert grading["kind"] == kind and body["reconstruction"] == method
    words = body["mesh"]["volumes"]
    widths = list(map(decoded,words))
    reference = expected_widths(grading, config["mesh"]["cells"])
    edges = list(accumulate(reference,initial=Fraction(0)))
    for i, (actual, exact) in enumerate(zip(widths,reference,strict=True)):
        close(actual,float(exact),"resolved periodic line width")
        center = body["mesh"]["centres"][i]
        close(decoded(center[0]),float(edges[i]+exact/2),"resolved periodic line center")
        assert decoded(center[1]) == 0
    assert (len(set(widths)) == 1) == (geometry != "periodic-line-graded")
    assert not body["mesh"]["outside"]
    for i, face in enumerate(body["mesh"]["inside"]):
        assert (face["owner"],face["neighbour"]) == (i,(i+1)%len(widths))
        assert tuple(map(decoded,face["area_words"])) == (1,0)
    assert len(body["mesh"]["inside"]) == len(widths)
    assert list(map(Fraction,body["reference_volumes"])) == list(map(Fraction,widths))
    check_clocks(config,body)
    if profile == LINE_PROFILES[1]:
        assert ordinary["kind"] == LINE_PROFILES[0]
        base = ordinary["run"]
        assert {k:v for k,v in body.items() if k not in ("case_sha256","steps")} == {
            k:v for k,v in base.items() if k not in ("case_sha256","steps")}
        assert body["steps"] == projected_steps(base)
        step, = base["steps"]
        assert expanded == {"schema_version":1,"kind":"f9-stage-expanded-v1",
                            "level":"binary64-replay","guarantee":False,"step_index":0,
                            "trace_sha256":trace["trace_sha256"],"step_sha256":digest(step),"step":step,
                            "case_sha256":body["case_sha256"],"executable_sha256":body["executable_sha256"]}
    else:
        step, = body["steps"]
    visit, = step["stages"]
    if method != "first-order":
        assert check_endpoints(config,body,visit)
    check_stage(visit,body["mesh"],Fraction(config["model"]["gamma"]),"legacy",
                config["time"]["cfl_max"],decoded(step["dt_word"]))
    return {"mesh_sha256":body["mesh_sha256"],"width_words":words,
            "trace_sha256":trace["trace_sha256"]}


def check_line_providers(install, target):
    binary = install/"bin/fv1d"
    cases = install/"share/cfdlean/f9"
    target.mkdir(parents=True)
    records, uniform = {}, {}
    for key, config in line_provider_cases(cases):
        path = cases/f"f9-line-provider-{key}.json"
        assert path.read_bytes() == canonical(config)
        run = target/key
        method = config["scheme"]["reconstruction"]
        profile = config["evidence"]["kind"]
        capture = invoke(binary,target,path,"--output",run)
        ordinary, expanded = None, None
        if profile == LINE_PROFILES[1]:
            replay = invoke(binary,target,path,"--f9-verify",run,"--f9-expand-step","0","--output",run)
            base = key.rsplit(".",1)[0]+"."+LINE_PROFILES[0]
            ordinary = json.loads((target/base/"f9-trace.json").read_bytes())
            expanded = json.loads((run/"f9-expanded-step.json").read_bytes())
        else:
            replay = invoke(binary,target,path,"--f9-verify",run)
        assert capture["kind"] == replay["kind"] == profile
        assert capture["status"] == "complete" and replay["status"] == "verified"
        trace = json.loads((run/"f9-trace.json").read_bytes())
        identity = {"case_sha256":digest_path(path),"executable_sha256":digest_path(binary)}
        assert all(trace["run"][key] == value for key,value in identity.items())
        records[key] = inspect_line_provider(key,config,trace,ordinary,expanded) | identity | {
            "capture":capture | {"exit":0}, "replay":replay | {"exit":0}}
        if key.startswith(("periodic-line.","periodic-line-equal-widths.")):
            body = {k:v for k,v in trace["run"].items() if k != "case_sha256"}
            assert uniform.setdefault((method,profile),(body,path,run))[0] == body

    controls = {}
    for profile in LINE_PROFILES:
        _,path,uniform_run = uniform["first-order",profile]
        foreign = cases/f"f9-line-provider-periodic-line-equal-widths.map.first-order.{profile}.json"
        refused = invoke(binary,target,foreign,"--f9-verify",uniform_run,status=2)
        assert refused["reason"] == "case-mismatch"
        controls[f"cross-provider.{profile}"] = {"case_sha256":digest_path(foreign),"result":refused | {"exit":2}}
        stage = json.loads(path.read_bytes())
        for name,(grading,reason) in INVALID_GRADING.items():
            case = target/f"invalid-{name}.{profile}.json"
            stage["mesh"]["grading"] = grading
            case.write_bytes(canonical(stage))
            refused = invoke(binary,target,case,"--output",target/f"rejected-{name}.{profile}",status=2)
            assert refused["reason"].startswith(reason)
            controls[f"{name}.{profile}"] = {"case_sha256":digest_path(case),"result":refused | {"exit":2}}
    (target/"producer-receipts.json").write_bytes(canonical(records))
    (target/"producer-controls.json").write_bytes(canonical({
        "executable_sha256":digest_path(binary),"controls":controls}))


def check_endpoints(case, body, stage):
    mean = [list(map(decoded, row)) for row in stage["input_words"]]
    check_samples(stage, mean)
    widths = list(map(float, map(Fraction, body["reference_volumes"])))
    groups = stage.get("raw_column_samples", stage["column_samples"])
    scheme = case["scheme"]
    changed = False
    for i, samples in enumerate(groups):
        group, = samples
        before, after = (i-1) % len(widths), (i+1) % len(widths)
        for component, values in enumerate(zip(*mean, strict=True)):
            if scheme["reconstruction"] == "weno-js5":
                endpoints = []
                for direction in (-1, 1):
                    stencil = [(i+direction*j) % len(widths) for j in range(-2, 3)]
                    endpoints.append(weno([widths[j] for j in stencil], [values[j] for j in stencil],
                                          scheme.get("weno_epsilon", 1e-6)))
                assert group["middle_words"] is not None
            else:
                sample = (values[before], values[i], values[after], widths[i]/2,
                          (widths[before]+widths[i])/2, (widths[i]+widths[after])/2)
                endpoints = expected_for_cell(scheme["limiter"], [sample], 0)
                assert group["middle_words"] is None
            for side, expected in zip(("left", "right"), endpoints, strict=True):
                actual = decoded(group[f"{side}_words"][component])
                close(actual, expected, "periodic raw endpoint")
                changed |= abs(actual-values[i]) > TOL*max(1, abs(values[i]))
    return changed


def check_install(install, target, group):
    from check_f9_compact import digest
    from check_f9_periodic_plane_samples import check_endpoints as check_plane_samples, check_geometry

    geometry, selected = group_selection(group)
    planar = geometry in PLANAR
    binary = install/"bin"/("fv2d" if planar else "fv1d")
    executable_sha = digest_path(binary)
    cases = install/"share/cfdlean/f9"

    def check(row):
        _, (method, _), correction, speed, _, _ = row
        name = name_for(*row)
        case_path = cases/f"{name}.json"
        case = json.loads(case_path.read_bytes())
        work = target/name
        work.mkdir(parents=True)
        output = work/"run"
        driver = partial(invoke, binary, work, case_path, deadline=monotonic()+600)
        capture = driver("--output", output)
        replay = driver("--f9-verify", output)
        assert capture["status"] == "complete" and replay["status"] == "verified"
        native = output/"f9-trace.json"
        original = native.read_bytes()
        trace = json.loads(original)
        body = trace["run"]
        checks = ["realized-transfer", "stage-clock", "changed-trace-word", "mean-and-face-polynomial"]
        check_clocks(case, body)
        if planar:
            check_geometry(case, body)
        check_samples_at_visit = check_plane_samples if planar else check_endpoints
        changed = False
        gamma = Fraction(case["model"]["gamma"])
        for step in body["steps"]:
            for visit in step["stages"]:
                if visit["kind"] == "forward":
                    changed |= check_samples_at_visit(case, body, visit)
                    if correction not in ("blend", "blend-reconstruction"):
                        check_stage(visit, body["mesh"], gamma, speed, case["time"]["cfl_max"], decoded(step["dt_word"]))
        assert changed
        checks.append("effective-slope" if method == "muscl" else "interior-sample")
        if correction == "blend":
            factors, defects = inspect_blend(case, trace)
            assert factors and defects
            checks.extend(("shared-face-factor", "simultaneous-cell-budget"))
        elif correction == "blend-reconstruction":
            inspect_reconstruction_blend(case, trace)
            checks.extend(("shared-face-factor", "reconstruction-moment-budget", "paired-entropy-transfer",
                           "actual-probe-prefix", "rounded-tableau-ledger"))
        elif correction == "epo":
            if any(0 < factor < 1 for factor in inspect_epo(case, body)):
                checks.append("active-radial-factor")
        keys = executed_keys(case, trace, decoded)
        trace_sha = trace["trace_sha256"]
        body["steps"][0]["stages"][0]["time_word"] = word(1/8)
        trace["trace_sha256"] = digest(body)
        try:
            native.write_bytes(canonical(trace))
            assert driver("--f9-verify", output, status=2)["reason"] == "f9-stage-ledger-mismatch"
        finally:
            native.write_bytes(original)
        receipt = {"case": name, "case_sha256": digest_path(case_path), "executable_sha256": executable_sha,
                   "trace_sha256": trace_sha, "executed_selectors": keys, "checked_controls": checks,
                   "capture": capture | {"exit": 0}, "replay": replay | {"exit": 0}}
        (work/"receipt.json").write_bytes(canonical(receipt))

    with ThreadPoolExecutor(max_workers=2) as pool:
        for _ in pool.map(check, selected):
            pass
