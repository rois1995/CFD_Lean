"""Exercise the shared reconstructed Euler routes on installed periodic meshes."""

from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from functools import partial
from itertools import product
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

    geometry, tableaux = GROUPS[group]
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
        for _ in pool.map(check, rows((geometry,), tableaux)):
            pass
