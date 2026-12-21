"""Check the realized physical branches on short installed F9 correction routes."""

import csv
import hashlib
import json
import re
import subprocess
from fractions import Fraction
from functools import partial
from itertools import product
from pathlib import Path
from time import monotonic

from check_f8_installed import check_branch, exact_words, fields, flux_oracle, indexed_mesh, line_mesh, patch, pressure, word
from check_f9_installed import canonical, decoded, digest_path, invoke
from f9_executed_keys import executed_keys


REGIMES = {
    "pressure": (0, {"slip-wall-pressure", "symmetry"}),
    "reflected": (0, {"slip-wall-reflected", "symmetry"}),
    "subsonic": (1/4, {"subsonic-inflow", "subsonic-outflow"}),
    "supersonic": (2, {"supersonic-inflow", "supersonic-outflow"}),
}
ROWS = tuple(product((1, 2), REGIMES, ("check", "epo", "blend"), ("muscl", "weno-js5")))
WENO_EPO_REFUSALS = {1: {"pressure": 6, "reflected": 6, "supersonic": 1},
                    2: {"pressure": 0, "reflected": 0, "supersonic": 0}}
ROOT = Path(__file__).resolve().parents[1]


def check_refused_selectors(install, target):
    from check_f9_blend import check_joint_budget
    from check_f9_muscl_closure import closure_case
    from fv1d_reference import weno

    schema = (ROOT / "CaseFile/Schema.lean").read_text()
    limiters, = re.findall(r'^def limiters : List String := \[([^]]+)\]', schema, re.M)
    cases = [(f"{family}-with-muscl-limiter", limiter, {"reconstruction": order, "limiter": limiter},
              "$.scheme.limiter: limiter is only used with muscl reconstruction")
             for (family, order), limiter in product((("first-order", "first-order"), ("weno", "weno-js5")),
                                                    re.findall(r'"([^"]+)"', limiters))]
    cases += [("first-order-with-correction", correction,
               {"reconstruction": "first-order", "correction": correction}, "first-order-correction")
              for correction in ("check", "epo", "blend", "blend-reconstruction")]
    target.mkdir(parents=True)
    observed = {}
    for dimension in (1, 2):
        binary = install / "bin" / f"fv{dimension}d"
        binary_sha = digest_path(binary)

        def record(family, choice, case, refusal, **evidence):
            key = f"f9-stage-v1.{family}.{choice}"
            observed.setdefault(key, []).append({
                "dimension": dimension, "case_sha256": digest_path(case), "executable_sha256": binary_sha,
                "reason": refusal["reason"], **evidence,
            })

        def verify_refusal(family, choice, config, reason, *, first_visit=False):
            case = target / f"{dimension}d.{family}.{choice}.json"
            case.write_bytes(canonical(config))
            output = target / f"{case.stem}-output"
            refusal = invoke(binary, target, case, "--output", output, status=2)
            assert reason in refusal["reason"], refusal
            if first_visit:
                assert (refusal["step"], refusal["fe_label"]) == (0, 0)
            assert not output.exists()
            record(family, choice, case, refusal)

        def reject_trace(control, case, output, original, trace, reason="f9-stage-ledger-mismatch", *, deadline=None, **evidence):
            trace["trace_sha256"] = hashlib.sha256(canonical(trace["run"])).hexdigest()
            mutation = canonical(trace)
            native = output/"f9-trace.json"
            try:
                native.write_bytes(mutation)
                refusal = invoke(binary, target, case, "--f9-verify", output, status=2, deadline=deadline)
                assert refusal["reason"] == reason, refusal
            finally:
                native.write_bytes(original)
            (target/f"{dimension}d-{control}.json").write_bytes(mutation)
            record(control, "na", case, refusal, trace_sha256=trace["trace_sha256"], **evidence)

        for family, choice, scheme, reason in cases:
            config = case_for(dimension, "pressure", "check")
            config["scheme"] = scheme
            config["initial_condition"] = {"fields": {"rho": "sqrt(-1)"}}
            verify_refusal(family, choice, config, reason)

        for order in ("first-order", "muscl", "weno-js5"):
            config = case_for(dimension, "pressure", "check", order)
            del config["evidence"]
            del config["scheme"]["correction"]
            verify_refusal("physical-v2-without-stage-evidence", order, config, "f9-stage-evidence-required")

        config = case_for(dimension, "pressure", "check")
        config["boundary_condition"]["kind"] = "euler-physical-v1"
        verify_refusal("historical-v1-with-f9-selection", "na", config, "f9-physical-schema")

        config = case_for(dimension, "pressure", "undeclared-fallback")
        verify_refusal("unknown-fallback", "na", config, "$.scheme.correction")

        config = case_for(dimension, "pressure", "check")
        config["time"] = {"integrator": "fe", "policy": "adaptive", "steps": 1, "cfl": 1/256}
        verify_refusal("adaptive-step-count", "na", config, "steps is only allowed with the fixed policy")

        config = case_for(dimension, "pressure", "check")
        config["time"]["cfl_max"] = 1/2**30
        verify_refusal("stage-cfl-exceeded", "na", config, "stage-cfl-mismatch", first_visit=True)

        config = case_for(dimension, "subsonic", "check")
        config["initial_condition"]["fields"] = fields(1, 1, [0] * dimension)
        verify_refusal("sonic-or-stagnant-open", "na", config, "stagnant-open", first_visit=True)

        config = case_for(dimension, "subsonic", "check")
        config["model"]["gamma"] = 7/4
        config["scheme"]["rusanov_speed"] = "wave-bound"
        verify_refusal("invalid-wave-domain", "na", config, "wave-bound-gamma", first_visit=True)

        config = case_for(dimension, "pressure", "epo", "weno-js5")
        verify_refusal("mean-over-budget", "na", config, "entropy-budget-exceeded", first_visit=True)

        config = case_for(dimension, "reflected", "check")
        config["initial_condition"]["fields"] = fields(1, 1, [2] + [0] * (dimension - 1))
        verify_refusal("nonpositive-reflected-pressure", "na", config, "nonpositive-wall-pressure", first_visit=True)

        config = closure_case("line" if dimension == 1 else "mixed-sheared", "vanleer", None)
        config["mesh"] = (line_mesh({"domain": ("0", "1"), "cells": 1}) if dimension == 1
                          else indexed_mesh((1, 4), (("0", "1"), ("0", "1")), shear="1/4"))
        verify_refusal("insufficient-stencil", "na", config, "invalid-bounded-muscl-line", first_visit=True)

        if dimension == 1:
            path = install / "share/cfdlean/f9/mobile-shock-1d.json"
            config = json.loads(path.read_bytes())
            config["boundary_condition"]["kind"] = "euler-physical-v2"
            config["evidence"] = {"kind": "f9-stage-v1"}
            verify_refusal("historical-window-on-f9-path", "na", config, "f9-measurement-window")
        else:
            config = case_for(2, "pressure", "check")
            mesh = indexed_mesh((1, 1), (("0", "1/2"), ("0", "1/2")))
            cell, = mesh["cells"]
            mesh["cells"].append(cell | {"vertices": [[x+1/2, y+1/2] for x, y in cell["vertices"]]})
            mesh["boundaries"] += [
                edge | {"owner":1, "center": [x+1/2 for x in edge["center"]]} for edge in mesh["boundaries"]
            ]
            config["mesh"] = mesh
            verify_refusal("invalid-affine-chart", "na", config, "inapplicable-affine-chart")

        config = case_for(dimension, "subsonic", "check", "weno-js5")
        case = target / f"{dimension}d-replay-mutations.json"
        case.write_bytes(canonical(config))
        output = target / f"{dimension}d-replay-mutations"
        assert invoke(binary, target, case, "--output", output)["status"] == "complete"
        assert invoke(binary, target, case, "--f9-verify", output)["status"] == "verified"
        native = output / "f9-trace.json"
        original = native.read_bytes()
        for control in ("wrong-branch", "wrong-binary", "wrong-mesh", "changed-stage-time",
                        "changed-coefficient", "altered-interior-sample", "outlet-pressure-in-energy"):
            trace = json.loads(original)
            body = trace["run"]
            stage = body["steps"][0]["stages"][0]
            reason = "f9-stage-ledger-mismatch"
            if control == "wrong-branch":
                outlet = next(face for face in stage["boundary"] if face["patch"] == "east")
                realized = outlet["nodes"][0]["realized"]
                assert realized["branch"] == "subsonic-outflow"
                realized["branch"] = "supersonic-outflow"
            elif control == "wrong-binary":
                body["executable_sha256"] = "0"*64
                reason = "executable-mismatch"
            elif control == "wrong-mesh":
                volumes = body["mesh"]["volumes"]
                volumes[0] = str(int(volumes[0]) ^ 1)
                body["mesh_sha256"] = hashlib.sha256(canonical(body["mesh"])).hexdigest()
            elif control == "changed-stage-time":
                stage["time_word"] = word(1/8)
            elif control == "changed-coefficient":
                node = stage["interior"][0]["nodes"][0]
                node["coefficient_word"] = str(int(node["coefficient_word"]) ^ 1)
            elif control == "altered-interior-sample":
                middle = stage["column_samples"][0][0]["middle_words"]
                middle[0] = str(int(middle[0]) ^ 1)
            else:
                put_outlet_pressure_in_energy(stage)
            reject_trace(control, case, output, original, trace, reason)

        packaged = install / "share/cfdlean/f9"
        suffix = "line" if dimension == 1 else "sheared"
        fixtures = {
            "altered-coefficient": f"f9-epo-muscl-{suffix}",
            "mismatched-shared-factor": f"f9-blend-muscl-{suffix}",
            "missing-moment-witness": f"f9-bc-{dimension}d-subsonic-check-muscl",
        }
        for control, name in fixtures.items():
            case = packaged / f"{name}.json"
            output = target / f"{dimension}d-{control}"
            assert invoke(binary, target, case, "--output", output)["status"] == "complete"
            assert invoke(binary, target, case, "--f9-verify", output)["status"] == "verified"
            native = output / "f9-trace.json"
            original = native.read_bytes()
            trace = json.loads(original)
            body = trace["run"]
            visit = body["steps"][0]["stages"][0]
            if control == "altered-coefficient":
                factor = visit["epo_factors"][0]
                factor["factor"] = "0" if Fraction(factor["factor"]) == 1 else "1"
            elif control == "mismatched-shared-factor":
                factor = visit["face_blend_checks"]["interior"][0]
                factor["factor"] = "1" if factor["factor"] == "0" else "0"
            else:
                del body["muscl_closure"][0]["right"]["moment_weights"]
            reject_trace(control, case, output, original, trace)

        config = case_for(dimension, "subsonic", "check", "weno-js5")
        config["initial_condition"]["fields"] = fields("1+x/4", 1, [1/4] + [0]*(dimension-1))
        config["scheme"]["weno_epsilon"] = 1e-6
        case = target/f"{dimension}d-wrap-case.json"
        case.write_bytes(canonical(config))
        output = target/f"{dimension}d-wrap"
        assert invoke(binary, target, case, "--output", output)["status"] == "complete"
        assert invoke(binary, target, case, "--f9-verify", output)["status"] == "verified"
        original = (output/"f9-trace.json").read_bytes()
        trace = json.loads(original)
        visit = trace["run"]["steps"][0]["stages"][0]
        face = next(face for face in visit["boundary"] if face["patch"] == "west")
        owner = face["owner"]["cell"]
        assert owner == 0
        density = [decoded(row[0]) for row in visit["input_words"][:8]]
        stencil = [(owner-offset) % 8 for offset in range(-2, 3)]
        wrapped = weno([1/8]*5, [density[j] for j in stencil], config["scheme"]["weno_epsilon"])
        sample = visit["column_samples"][owner][0]["left_words"]
        owner_words = face["nodes"][0]["owner_words"]
        assert sample[0] == owner_words[0] and abs(decoded(sample[0])-1) < 2**-40
        assert abs(decoded(sample[0])-wrapped) > 2**-25
        sample[0] = owner_words[0] = word(wrapped)
        reject_trace("periodic-wrap-at-patch", case, output, original, trace)

        case = packaged / f"f9-blend-overdraw-{dimension}d.json"
        output = target / f"{dimension}d-overdraw"
        deadline = monotonic() + 600
        assert invoke(binary, target, case, "--output", output, deadline=deadline)["status"] == "complete"
        assert invoke(binary, target, case, "--f9-verify", output, deadline=deadline)["status"] == "verified"
        original = (output / "f9-trace.json").read_bytes()
        trace = json.loads(original)
        body = trace["run"]
        assert body["case_sha256"] == digest_path(case)
        assert body["executable_sha256"] == binary_sha
        accepted_digest = trace["trace_sha256"]
        assert accepted_digest == hashlib.sha256(canonical(body)).hexdigest()
        index, evidence = check_joint_budget(trace)
        factor = body["steps"][0]["stages"][0]["face_blend_checks"]["interior"][index]
        factor["factor"] = "1"
        reject_trace("simultaneous-overdraw", case, output, original, trace,
                     deadline=deadline, accepted_trace_sha256=accepted_digest, **evidence)
    (target / "receipt.json").write_bytes(canonical({"refused_selectors": observed}))


def fixture_name(dimension, regime, correction, method):
    return f"f9-bc-{dimension}d-{regime}-{correction}-{method}"


def case_for(dimension, regime, correction, method="muscl"):
    velocity = [REGIMES[regime][0]] + [0] * (dimension - 1)
    if regime in {"subsonic", "supersonic"}:
        outlet_pressure = 9/8 if regime == "subsonic" and correction == "check" else 1
        patches = [patch("west", "open", fields(1, 1, velocity)),
                   patch("east", "open", fields(None, outlet_pressure, None))]
    else:
        realization = "reflected-rusanov" if regime == "reflected" else "pressure"
        patches = [patch("west", "slip-wall", realization=realization), patch("east", "symmetry")]
    if dimension == 2:
        patches += [patch("south", "symmetry"), patch("north", "symmetry")]
    mesh = (line_mesh({"domain": ("0", "1"), "cells": 8}) if dimension == 1 else
            indexed_mesh((8, 8), (("0", "1"), ("0", "1"))))
    scheme = {"reconstruction": method, "correction": correction, "rusanov_speed": "endpoints"}
    if method == "muscl":
        scheme["limiter"] = "vanleer"
    return {
        "schema_version": dimension, "model": {"name": "euler", "gamma": 1.5},
        "mesh": mesh,
        "initial_condition": {"fields": fields("if x >= 3/8 and x < 5/8 then 9/8 else 1", 1, velocity)},
        "boundary_condition": {"kind": "euler-physical-v2", "patches": patches},
        "scheme": scheme,
        "time": {"policy": "fixed", "integrator": "fe", "dt": 1/4096, "steps": 1, "cfl_max": 1/8},
        "evidence": {"kind": "f9-stage-v1"},
    }


def legacy_shape_cases():
    triangle = json.loads((ROOT/"cases/fixed-euler-triangles.json").read_bytes())
    trapezoid = dict(triangle)
    trapezoid["description"] = "One nonaffine copy-owner trapezoid on the historical Euler route."
    trapezoid["mesh"] = {"kind": "indexed-2d",
        "cells":[{"volume":7/8,"vertices":[[0,0],[1,0],[.75,1],[0,1]]}],
        "faces":[], "boundaries":[{"owner":0,"area":area} for area in ((0,-1),(1,1/4),(0,3/4),(-1,0))]}
    trapezoid["initial_condition"] = {"values":triangle["initial_condition"]["values"][:1]}
    trapezoid["time"] = triangle["time"] | {"dt":1/4096}
    return {"triangle":triangle,"trapezoid":trapezoid}


def check_legacy_shapes(install, target):
    binary = install/"bin/fv2d"
    baselines = json.loads((ROOT/"benchmarks/fv2d/indexed-case-output-baseline.json").read_bytes())
    for name in legacy_shape_cases():
        case = install/"share/cfdlean/f9"/f"legacy-shape-{name}.json"
        work = target/name
        work.mkdir(parents=True)
        output = work/"historical"
        subprocess.run([str(binary),"--case",str(case),"--output",str(output)], cwd=work, check=True,
                       capture_output=True, timeout=600)
        if name == "triangle":
            for relative, expected in baselines["runs"]["euler-triangles"].items():
                if relative != "manifest_without_arguments":
                    assert digest_path(output/relative) == expected
        else:
            states = []
            for label in (0,1):
                with (output/"snapshots"/f"solution_{label:06d}.csv").open() as stream:
                    row, = csv.DictReader(stream)
                states.append(tuple(row[key] for key in ("density","x_momentum_density",
                                                         "y_momentum_density","total_energy_density")))
            assert states[0] == states[1]
        configuration = json.loads(case.read_bytes())
        configuration["evidence"] = {"kind":"f9-stage-v1"}
        refused = {}
        for method in ("muscl","weno-js5"):
            configuration["scheme"]["reconstruction"] = method
            invalid = work/f"{method}.json"
            invalid.write_bytes(canonical(configuration))
            record = invoke(binary,work,invalid,"--output",work/"f9-request",status=2)
            assert record["reason"] == ("shape" if name == "triangle" else "invalid-boundary-cell")
            assert not (work/"f9-request/f9-trace.json").exists()
            refused[method] = record
        receipt = {"historical":"passed","f9_stage_requests":refused,"executable_sha256":digest_path(binary)}
        (work/"receipt.json").write_bytes(canonical(receipt))


def stage_cases(cases):
    for row in ROWS:
        case = cases / f"{fixture_name(*row)}.json"
        case.write_bytes(canonical(case_for(*row)))
    for name, config in legacy_shape_cases().items():
        (cases/f"legacy-shape-{name}.json").write_bytes(canonical(config))


def check_transfers(config, stage):
    gamma = Fraction(config["model"]["gamma"])
    policies = {item["name"]: item for item in config["boundary_condition"]["patches"]}
    observed = set()
    for face in stage["boundary"]:
        area = exact_words(face["area_words"])
        policy = policies[face["patch"]]
        for node in face["nodes"]:
            realization = node["realized"]
            branch = realization["branch"]
            owner = exact_words(node["owner_words"])
            samples = {sample["field"]: exact_words((sample["word"],))[0]
                       for sample in realization["samples"]}
            for name, value in samples.items():
                prescribed = policy.get("fields", {}).get(name, 0)
                assert value == Fraction(prescribed)
            check_branch(gamma, area, owner, policy, samples, branch)
            rate, = exact_words((realization["coefficient_word"],))
            expected = flux_oracle(gamma, area, owner, branch, samples, rate)
            actual = exact_words(realization["transfer_words"])
            assert all(abs(x-y) <= Fraction(1, 2**44)*(1+abs(y))
                       for x, y in zip(actual, expected, strict=True))
            observed.add(branch)
    return observed


def put_outlet_pressure_in_energy(stage):
    face = next(face for face in stage["boundary"] if face["patch"] == "east")
    area = exact_words(face["area_words"])
    energy_change = 0.0
    for node in face["nodes"]:
        realized = node["realized"]
        owner = exact_words(node["owner_words"])
        normal = sum(a*m for a, m in zip(area, owner[1:-1], strict=True)) / owner[0]
        pressure_difference = Fraction(9, 8) - pressure(Fraction(3, 2), owner)
        change = float(pressure_difference * normal)
        assert change
        realized["transfer_words"][-1] = word(decoded(realized["transfer_words"][-1]) + change)
        energy_change += decoded(node["weight_word"]) * change
    assert energy_change
    face["transfer_words"][-1] = word(decoded(face["transfer_words"][-1]) + energy_change)


def check_install(install, target):
    refused = {}
    for dimension, regime, correction, method in ROWS:
        name = fixture_name(dimension, regime, correction, method)
        work = (target / "boundary-refusals" if method == "weno-js5" and correction == "epo"
                and regime in WENO_EPO_REFUSALS[dimension] else target) / name
        work.mkdir(parents=True)
        binary = install / "bin" / f"fv{dimension}d"
        case = install / "share/cfdlean/f9" / f"{name}.json"
        command = partial(invoke, binary, work, deadline=monotonic() + 600)
        output = work / "run"
        config = json.loads(case.read_bytes())
        if work.parent != target:
            record = command(case, "--output", output, status=2)
            assert record["reason"] == "entropy-budget-exceeded"
            assert record["step"] == record["fe_label"] == 0
            assert record["incidence"] == WENO_EPO_REFUSALS[dimension][regime]
            assert not (output / "f9-trace.json").exists()
            refused[name] = record | {"case_sha256": digest_path(case), "executable_sha256": digest_path(binary)}
            continue
        assert command(case, "--output", output)["status"] == "complete"
        assert command(case, "--f9-verify", output)["status"] == "verified"
        trace_file = output / "f9-trace.json"
        original = trace_file.read_bytes()
        trace = json.loads(original)
        run = trace["run"]
        assert trace["trace_sha256"] == hashlib.sha256(canonical(run)).hexdigest()
        assert run["case_sha256"] == digest_path(case)
        assert run["executable_sha256"] == digest_path(binary)
        stage, = run["steps"][0]["stages"]
        expected = REGIMES[regime][1]
        if dimension == 2:
            expected = expected | {"symmetry"}
        assert check_transfers(config, stage) == expected
        if regime == "subsonic" and correction == "check" and method == "muscl":
            put_outlet_pressure_in_energy(stage)
            trace["trace_sha256"] = hashlib.sha256(canonical(run)).hexdigest()
            trace_file.write_bytes(canonical(trace))
            try:
                rejection = command(case, "--f9-verify", output, status=2)
                assert rejection["reason"] == "f9-stage-ledger-mismatch"
            finally:
                trace_file.write_bytes(original)
            trace = json.loads(original)
        receipt = {"case": name, "executable_sha256": run["executable_sha256"],
                   "case_sha256": run["case_sha256"], "trace_sha256": trace["trace_sha256"],
                   "executed_selectors": executed_keys(config, trace, decoded)}
        (work / "receipt.json").write_bytes(canonical(receipt))
    (target / "boundary-refusals/receipt.json").write_bytes(canonical(refused))
