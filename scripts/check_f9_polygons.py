"""Dyadic conforming polygon cases for both installed F9 stage profiles."""

from fractions import Fraction


CYCLES = {
    "triangular": (((0, 0), (1, 0), (1, 1)), ((0, 0), (1, 1), (0, 1))),
    "nonaffine": (((0, 0), (1/2, 0), (3/8, 1), (0, 1)),
                  ((1/2, 0), (1, 0), (1, 1), (3/8, 1))),
    "mixed": (((0, 0), (1, 0), (1, 1/2)), ((0, 0), (1, 1/2), (1, 1), (0, 1))),
}
SHAPES = {"triangular": "triangle", "nonaffine": "nonaffine-polygon", "mixed": "mixed-polygon"}


def polygon_mesh(cycles, physical):
    cells, inside = [], []
    opposite = {}
    for owner, vertices in enumerate(cycles):
        edges = zip(vertices, (*vertices[1:], vertices[0]), strict=True)
        volume = Fraction(0)
        for start, finish in edges:
            x, y = start
            u, v = finish
            volume += Fraction(x)*Fraction(v) - Fraction(y)*Fraction(u)
            incident = opposite.pop((finish, start), None)
            if incident is None:
                assert (start, finish) not in opposite
                opposite[start, finish] = owner
            else:
                inside.append({"owner": incident, "neighbour": owner, "area": [y-v, u-x]})
        assert volume > 0
        cells.append({"vertices": vertices, "volume": float(volume/2)})
    boundary = []
    for ((x, y), (u, v)), owner in opposite.items():
        face = {"owner": owner, "area": [v-y, x-u]}
        if physical:
            side, = (name for places, name in (((x, u), "west"), ((x-1, u-1), "east"),
                                               ((y, v), "south"), ((y-1, v-1), "north"))
                     if places == (0, 0))
            face.update(name=side, center=[(x+u)/2, (y+v)/2])
        boundary.append(face)
    return {"kind": "indexed-2d", "cells": cells, "faces": inside, "boundaries": boundary}


def resource_case(counts, case_name, profile):
    cycles = [[(i/256 + 2.0*cell, (i/256)**2) for i in range(count)]
              for cell, count in enumerate(counts)]
    description = ("257-vertex simple cell for the checked geometry resource limit"
                   if case_name == "per-cell-257" else f"Checked polygon geometry resource control {case_name}")
    return {
        "schema_version": 2, "description": description,
        "mesh": polygon_mesh(cycles, physical=False),
        "model": {"name": "euler", "gamma": 1.5},
        "initial_condition": {"values": [{"density": 1, "pressure": 1, "velocity": [0, 0]}
                                         for _ in cycles]},
        "boundary_condition": {"kind": "copy-owner"},
        "scheme": {"reconstruction": "first-order"},
        "time": {"policy": "fixed", "steps": 1, "dt": 1/4096, "cfl_max": 1/8, "integrator": "fe"},
        "evidence": {"kind": profile},
    }


def geometry_cases(triangle):
    from copy import deepcopy

    from check_f8_installed import fields, indexed_mesh, patch

    base = deepcopy(triangle)
    base["model"]["gamma"] = 1.5
    base["time"].update(dt=1/4096, cfl_max=1/8)
    cases = {}
    for name, other in {
        "nested": ((1/4, 1/4), (3/4, 1/4), (1/4, 3/4)),
        "cross-cell-edge": ((1, -1), (3, -1), (1, 3/2)),
    }.items():
        cycles = tuple(tuple((float(x), float(y)) for x, y in cell)
                       for cell in (((0, 0), (2, 0), (0, 2)), other))
        cases[name] = (base | {"mesh": polygon_mesh(cycles, False)}, "invalid-boundary-cell")

    physical = deepcopy(base)
    borders = physical["mesh"]["boundaries"]
    for border, midpoint in zip(borders, ((1, 0), (2, 1/2), (1, 3/2), (0, 1)), strict=True):
        border.update(name="outer", center=list(midpoint))
    physical["boundary_condition"] = {
        "kind": "euler-physical-v2", "patches": [patch("outer", "far-field", fields(1, 1, [1/4, 0]))],
    }
    physical["initial_condition"] = {"fields": fields("1+x/32", "1+x/64", [1/4, 0])}
    cases["correct-physical-centre"] = (deepcopy(physical), None)
    borders[0]["center"] = [9/8, 0]
    cases["wrong-physical-centre"] = (physical, "boundary-orientation-mismatch")

    for suffix, cfg in (("", base),
                        ("-trapezoid", base | {"mesh": polygon_mesh(CYCLES["nonaffine"], False)})):
        for name, key, value, reason in (
            ("bad-limiter", "limiter", "vanleer", "$.scheme.limiter: limiter is only used with muscl reconstruction"),
            ("bad-correction", "correction", "check", "first-order-correction"),
        ):
            cases[name+suffix] = (cfg | {"scheme": cfg["scheme"] | {key: value}}, reason)

    excessive = deepcopy(base)
    excessive["mesh"]["boundaries"] += [excessive["mesh"]["boundaries"][0]] * 5
    cases["incomplete-over-old-record-cap"] = (excessive, "incomplete-boundary-incidences")
    canonical = deepcopy(base)
    canonical["mesh"] = indexed_mesh((2, 2), (("0", "1"), ("0", "1")))
    for face in canonical["mesh"]["boundaries"]:
        del face["center"]
    canonical["initial_condition"] = {"fields": fields("1+x/32", "1+x/64", [1/4, 0])}
    cyclic = deepcopy(canonical)
    for cell in cyclic["mesh"]["cells"]:
        vertices = cell["vertices"]
        cell["vertices"] = vertices[1:] + vertices[:1]
    cases["canonical-quad-projection"] = (canonical, None)
    cases["cyclic-quad-projection"] = (cyclic, None)

    changed = deepcopy(base)
    changed["mesh"]["faces"][0]["area"][0] += 1/16
    cases["wrong-normal"] = (changed, "boundary-orientation-mismatch")
    changed = deepcopy(base)
    face = changed["mesh"]["faces"][0]
    face["owner"], face["neighbour"] = face["neighbour"], face["owner"]
    cases["reversed-owner-neighbour"] = (changed, "boundary-orientation-mismatch")
    changed = deepcopy(base)
    changed["mesh"]["cells"][0]["vertices"].reverse()
    cases["clockwise-cell"] = (changed, "invalid-boundary-cell")
    changed = deepcopy(base)
    changed["mesh"]["cells"][0]["vertices"][2] = changed["mesh"]["cells"][0]["vertices"][1]
    cases["repeated-vertex"] = (changed, "invalid-boundary-cell")
    changed = deepcopy(base)
    changed["mesh"]["cells"][0]["volume"] += 1/16
    cases["wrong-volume"] = (changed, "invalid-boundary-cell")
    changed = deepcopy(base)
    changed["mesh"]["boundaries"].pop()
    cases["open-cycle"] = (changed, "incomplete-boundary-incidences")
    changed = deepcopy(base)
    changed["mesh"]["boundaries"][-1] = changed["mesh"]["boundaries"][0]
    cases["duplicate-occurrence"] = (changed, "duplicate-boundary-incidence")
    changed = deepcopy(base)
    changed["mesh"]["name"] = "rectangle"
    changed["mesh"]["faces"][0]["area"] = [1, 0]
    cases["misnamed-invalid-geometry"] = (changed, "boundary-orientation-mismatch")
    cases["misnamed-valid-triangle"] = (base | {"mesh": base["mesh"] | {"name": "rectangle"}}, None)

    cell = ((0, 0), (2, 2), (0, 2), (2, 0), (2, 3))
    cfg = base | {"mesh": polygon_mesh((cell,), False),
                  "initial_condition": {"values": base["initial_condition"]["values"][:1]}}
    cases["self-crossing-cell"] = (cfg, "invalid-boundary-cell")
    cell = ((0, 0), (1, 0), (1, 1/2), (1/2, 1/2), (1/2, 1), (0, 1))
    cfg = base | {"mesh": polygon_mesh((cell,), False),
                  "initial_condition": {"values": base["initial_condition"]["values"][:1]}}
    cases["coincident-area-vectors"] = (cfg, "ambiguous-polygon-incidence")

    left = ((0, 0), (1/2, 0), (1/2, 1), (0, 1))
    lower = ((1/2, 0), (1, 0), (1/2, 1/2))
    upper = ((1/2, 1/2), (1, 0), (1, 1), (1/2, 1))
    mesh = polygon_mesh((left, lower, upper), False)
    mesh["boundaries"].remove({"owner": 0, "area": [1, 0]})
    mesh["boundaries"].remove({"owner": 1, "area": [-1/2, 0]})
    mesh["faces"].insert(0, {"owner": 0, "neighbour": 1, "area": [1, 0]})
    cases["unsplit-t-junction"] = (base | {"mesh": mesh, "initial_condition": {
        "values": [*base["initial_condition"]["values"], base["initial_condition"]["values"][-1]],
    }}, "boundary-orientation-mismatch")
    return cases


def legacy_controls():
    import json
    from pathlib import Path
    from check_f9_installed import digest_path

    root = Path(__file__).resolve().parents[1]
    path = root/"benchmarks/fv2d/f9-polygon-legacy-controls.json"
    assert digest_path(path) == "3cceeab72aaf08e9ef12c8d5bdebecd6760fd626acb9aa1a464f2567dcb7a28d"
    return json.loads(path.read_bytes())


def stage_controls(fixtures):
    import json
    from check_f9_installed import canonical

    tagged_triangle = json.loads((fixtures/"legacy-shape-triangle.json").read_bytes())
    for name, (case, _) in geometry_cases(tagged_triangle).items():
        for profile in ("f9-stage-v1", "f9-stage-compact-v1"):
            (fixtures/f"polygon-{name}-{profile}.json").write_bytes(
                canonical(case | {"evidence": {"kind": profile}}))
    for name, row in legacy_controls().items():
        case = row["configuration"]
        (fixtures/f"polygon-predecessor-{name}.json").write_bytes(canonical(case))
        for profile in row["stages"]:
            (fixtures/f"polygon-predecessor-{name}-{profile}.json").write_bytes(canonical(
                case | {"time": case["time"] | {"cfl_max": 1/8}, "evidence": {"kind": profile}}))
    for name, counts in (("per-cell-256", [256]), ("total-4096", [256]*16),
                         ("total-4097", [256]*15+[254, 3]), ("per-cell-257", [257])):
        for profile in ("f9-stage-v1", "f9-stage-compact-v1"):
            (fixtures/f"polygon-{name}-{profile}.json").write_bytes(canonical(resource_case(counts, name, profile)))


GEOMETRY_SUITE = "polygon-controls"


def check_install(install, target):
    import json
    import subprocess
    from functools import partial
    from time import monotonic

    from check_f9_compact import KIND, digest
    from check_f9_installed import canonical, digest_path, invoke

    target.mkdir(parents=True)
    fixtures = install/"share/cfdlean/f9"
    binary = install/"bin/fv2d"
    binary_digest = digest_path(binary)
    outcomes = {}

    def execute(case, name, arguments, code, profile, expected_status, reason=None, *, deadline):
        measure = target/f"{name}.resources"
        result = subprocess.run(
            ["/usr/bin/time", "-f", "%e %M", "-o", str(measure), str(binary), "--case", str(case),
             *map(str, arguments)], cwd=target, capture_output=True, timeout=deadline-monotonic(), check=False)
        outcome = json.loads(result.stdout)
        observed = (result.returncode, outcome["kind"], outcome["status"], outcome.get("reason"))
        assert observed == (code, profile, expected_status, reason), observed
        wall, rss = measure.read_text().splitlines()[-1].split()
        outcomes[name] = {"case_sha256": digest_path(case), "executable_sha256": binary_digest,
                          "exit": code, "result": outcome, "wall_seconds": float(wall),
                          "peak_rss_bytes": 1024*int(rss)}
        return outcome

    triangle = json.loads((fixtures/"legacy-shape-triangle.json").read_bytes())
    checks = {name: reason for name, (_, reason) in geometry_cases(triangle).items()}
    checks.update({"per-cell-256": None, "total-4096": None, "total-4097": "polygon-geometry-scope"})
    observed_quads = {}
    ordinary = "f9-stage-v1"
    for profile in (ordinary, KIND):
        for name, reason in checks.items():
            label = f"{name}-{profile}"
            case = fixtures/f"polygon-{label}.json"
            out = target/label
            deadline = monotonic()+600
            if reason:
                code, status = (4, "resource-exhausted") if reason == "polygon-geometry-scope" else (2, "refused")
                execute(case, label, ("--output", out), code, profile, status, reason, deadline=deadline)
                assert not out.exists()
                continue
            execute(case, label, ("--output", out), 0, profile, "complete", deadline=deadline)
            execute(case, label+"-replay", ("--f9-verify", out), 0, profile, "verified", deadline=deadline)
            native = out/"f9-trace.json"
            trace = json.loads(native.read_bytes())
            assert trace["trace_sha256"] == digest(trace["run"])
            assert trace["run"]["case_sha256"] == digest_path(case)
            assert trace["run"]["executable_sha256"] == binary_digest
            outcomes[label]["trace_sha256"] = trace["trace_sha256"]
            if name in {"canonical-quad-projection", "cyclic-quad-projection"}:
                observed_quads[name,profile] = trace
            if name == "cyclic-quad-projection":
                command = partial(invoke, binary, target, case, deadline=deadline)
                outcomes[f"edge-mutations-{profile}"] = {
                    "case_sha256": digest_path(case), "executable_sha256": binary_digest,
                    "refusals": check_edge_mutations(command, out, native, trace, profile),
                }

        template = (fixtures/f"polygon-per-cell-257-{profile}.json").read_bytes()
        for excess, reason in ((0, "polygon-geometry-scope"), (1, "report-limit")):
            label = f"geometry-bytes-{profile}-{excess}"
            padded = target/f"{label}.json"
            case_bytes = 64*1024*1024 + excess
            padded.write_bytes(template + b" "*(case_bytes-len(template)))
            try:
                execute(padded, label, ("--output", target/label), 4, profile if not excess else ordinary,
                        "resource-exhausted", reason, deadline=monotonic()+600)
            finally:
                padded.unlink()

    for profile in (ordinary, KIND):
        canonical_quad = observed_quads["canonical-quad-projection",profile]["run"]
        cyclic_quad = observed_quads["cyclic-quad-projection",profile]["run"]
        for key in ("initial_words", "final_words", "t_final_word"):
            assert canonical_quad[key] == cyclic_quad[key]
        first, = canonical_quad["steps"]
        second, = cyclic_quad["steps"]
        assert first["dt_word"] == second["dt_word"]
        original_visit, = first["stages"]
        relabeled_visit, = second["stages"]
        for key in ("output_words", "cell_rate_words", "time_word"):
            assert original_visit[key] == relabeled_visit[key]
        for key in ("interior", "boundary"):
            if profile == ordinary:
                assert [face["transfer_words"] for face in original_visit[key]] == [
                    face["transfer_words"] for face in relabeled_visit[key]]
                assert all("axis" in face["owner"] for face in original_visit[key])
                assert all("edge" in face["owner"] for face in relabeled_visit[key])
            else:
                assert original_visit[key] == relabeled_visit[key]
    for name, control in legacy_controls().items():
        case = fixtures/f"polygon-predecessor-{name}.json"
        assert digest_path(case) == control["historical_case_sha256"]
        old_output = target/f"predecessor-{name}-historical"
        subprocess.run([str(binary), "--case", str(case), "--output", str(old_output)],
                       cwd=target, capture_output=True, timeout=600, check=True)
        snapshots = sorted((old_output/"snapshots").glob("solution_*.csv"))
        assert digest_path(snapshots[-1]) == control["historical_final_sha256"]
        for profile, case_sha in control["stages"].items():
            label = f"predecessor-{name}-{profile}"
            case = fixtures/f"polygon-{label}.json"
            assert digest_path(case) == case_sha
            out = target/label
            deadline = monotonic()+600
            if name == "coincident-boundary-vectors":
                execute(case, label, ("--output", out), 2, profile, "refused",
                        "ambiguous-polygon-incidence", deadline=deadline)
                assert not out.exists()
            else:
                execute(case, label, ("--output", out), 0, profile, "complete", deadline=deadline)
                execute(case, label+"-replay", ("--f9-verify", out), 0, profile, "verified", deadline=deadline)

    (target/"receipt.json").write_bytes(canonical(outcomes))
    historical = check_legacy_schedule_parity(install, target/"historical-parity")
    assert all(value for row in historical.values() for key,value in row.items() if key.startswith("same_"))


def check_edge_mutations(command, out, native, trace, profile):
    from copy import deepcopy
    import json

    from check_f9_compact import KIND, digest
    from check_f9_installed import canonical

    if profile == KIND:
        expanded = out/"expanded"
        assert command("--f9-verify", out, "--f9-expand-step", "0", "--output", expanded)["status"] == "verified"
        result = json.loads((expanded/"f9-expanded-step.json").read_bytes())
        stage, = result["step"]["stages"]
        assert result["trace_sha256"] == trace["trace_sha256"]
        assert all("edge" in face["owner"] for group in ("interior", "boundary") for face in stage[group])
    original = native.read_bytes()
    refusals = {}
    for group in ("interior", "boundary") if profile != KIND else ("visit-digest",):
        changed = deepcopy(trace)
        visit, = changed["run"]["steps"][0]["stages"]
        if group == "visit-digest":
            visit["regenerated_stage_sha256"] = "0"*64
        else:
            visit[group][0]["owner"]["edge"] += 1
        changed["trace_sha256"] = digest(changed["run"])
        try:
            native.write_bytes(canonical(changed))
            refusal = command("--f9-verify", out, status=2)
            assert refusal["reason"] == "f9-stage-ledger-mismatch"
            refusals[group] = refusal | {"exit": 2, "trace_sha256": changed["trace_sha256"]}
        finally:
            native.write_bytes(original)
    return refusals


def check_legacy_schedule_parity(install, target):
    import csv
    import json
    from itertools import product
    import subprocess

    from check_f8_installed import word
    from check_f9_installed import canonical, decoded, digest_path, invoke
    from check_f9_schedule_routes import SCHEDULES
    from check_f9_speed_routes import check_stage

    fixtures = install/"share/cfdlean/f9"
    binary = install/"bin/fv2d"
    tagged = json.loads((fixtures/"legacy-shape-triangle.json").read_bytes())
    components = ("density", "x_momentum_density", "y_momentum_density", "total_energy_density")
    results = {}
    for shape, schedule in product(("tagged-triangle", *CYCLES), SCHEDULES):
        case = json.loads(canonical(tagged))
        if shape != "tagged-triangle":
            case["mesh"] = polygon_mesh(CYCLES[shape], False)
            case["model"]["gamma"] = 1.5
            case["initial_condition"]["values"] = [
                {"density": rho, "pressure": p, "velocity": [1/4, 0]}
                for rho, p in ((1, 1), (9/8, 33/32))]
        time = SCHEDULES[schedule] | {"integrator": "fe"}
        name = f"{shape}-{schedule}"
        work = target/name
        work.mkdir(parents=True)
        old = work/"historical.json"
        old.write_bytes(canonical(case | {"time": time}))
        stage = work/"stage.json"
        current = case | {"time": time | {"cfl_max": 1/8}, "evidence": {"kind": "f9-stage-v1"}}
        stage.write_bytes(canonical(current))
        historical, capture = work/"historical", work/"stage"
        previous = subprocess.run([str(binary),"--case",str(old),"--output",str(historical),"--dump"],
                                  cwd=work, capture_output=True, timeout=600, check=True)
        (work/"historical.stdout").write_bytes(previous.stdout)
        assert invoke(binary,work,stage,"--output",capture)["status"] == "complete"
        assert invoke(binary,work,stage,"--f9-verify",capture)["status"] == "verified"
        native = json.loads((capture/"f9-trace.json").read_bytes())
        body = native["run"]
        assert body["case_sha256"] == digest_path(stage) and body["executable_sha256"] == digest_path(binary)
        with (historical/"diagnostics.csv").open() as stream:
            diagnostics = list(csv.DictReader(stream))[1:]
        outputs = [body["initial_words"], *(step["stages"][0]["output_words"] for step in body["steps"])]
        state_words = []
        for snapshot in sorted((historical/"snapshots").glob("solution_*.csv")):
            with snapshot.open() as stream:
                state_words.append([[word(float(row[key])) for key in components] for row in csv.DictReader(stream)])
        equal_clocks, equal_rates = True, True
        for row, step in zip(diagnostics, body["steps"], strict=True):
            visit, = step["stages"]
            dt = decoded(step["dt_word"])
            equal_clocks &= (float(row["dt"]) == dt and float(row["time"]) == decoded(step["next_time_word"]))
            if row["cfl_used"]:
                equal_rates &= (float(row["cfl_used"]) == dt*max(map(decoded, visit["cell_rate_words"])))
            check_stage(visit, body["mesh"], Fraction(case["model"]["gamma"]), "legacy", 1/8, dt)
        record = {"case_sha256": digest_path(stage), "historical_case_sha256": digest_path(old),
                  "executable_sha256": digest_path(binary), "trace_sha256": native["trace_sha256"],
                  "same_state_words": state_words == outputs, "same_clock_words": equal_clocks,
                  "same_recorded_cfl": equal_rates}
        (work/"receipt.json").write_bytes(canonical(record))
        results[name] = record
    (target/"receipt.json").write_bytes(canonical(results))
    return results
