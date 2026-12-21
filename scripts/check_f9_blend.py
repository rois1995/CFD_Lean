"""Check common face factors and complete decoded entropy comparisons independently."""

import copy
import hashlib
import json
from fractions import Fraction as Q
from functools import partial
from time import monotonic

from check_f8_installed import audit_eta, audit_pair, audit_sum, exact_words, pressure
from check_f9_epo import check_enclosed
from check_f9_installed import canonical, close, decoded, digest_path, invoke

from f9_executed_keys import executed_keys


BLEND_CASES = (
    (1, "f9-blend-periodic-line", "f9-periodic-line"),
    (1, "f9-blend-muscl-line", "f9-periodic-line"),
    (2, "f9-blend-physical-sheared", "f9-physical-graded-sheared"),
    (2, "f9-blend-muscl-sheared", "f9-physical-graded-sheared"),
)


def stage_cases(cases):
    for _, name, predecessor in BLEND_CASES:
        config = json.loads((cases / f"{predecessor}.json").read_bytes())
        config["scheme"]["correction"] = "blend"
        config["time"].update(steps=1, integrator="fe")
        if "-muscl-" in name:
            config["scheme"].pop("weno_epsilon", None)
            config["scheme"].update(reconstruction="muscl", limiter="vanleer")
        (cases / f"{name}.json").write_bytes(canonical(config))


    triples = ((45, -7, 35), (31, 19, 39), (18, -9, 18), (28, -15, 36),
               (17, -1, 18), (29, 12, 17), (29, 12, 35), (25, 18, 20))

    def cell_values(values):
        return "".join(f"if x < {Q(i, 8)} then {Q(value, 32)} else "
                       for i, value in enumerate(values[:-1], 1)) + str(Q(values[-1], 32))

    rho, velocity, p = map(cell_values, zip(*triples, strict=True))
    for dimension in (1, 2):
        mesh = ({"cells": 8, "grading": {"kind": "uniform"}} if dimension == 1
                else {"cells": 8, "kind": "periodic-2d", "shear": 0})
        config = {
            "schema_version": dimension,
            "model": {"name": "euler", "gamma": 1.5},
            "mesh": mesh,
            "initial_condition": {"density": rho, "pressure": p, "sampling": {"kind": "center"},
                                  "velocity": velocity if dimension == 1 else [velocity, "0"]},
            "scheme": {"reconstruction": "muscl", "limiter": "vanleer", "correction": "blend"},
            "time": {"policy": "fixed", "steps": 1, "integrator": "fe", "dt": 1/256, "cfl_max": 1/4},
            "evidence": {"kind": "f9-stage-v1"},
        }
        (cases / f"f9-blend-overdraw-{dimension}d.json").write_bytes(canonical(config))


def check_joint_budget(trace):
    run = trace["run"]
    step, = run["steps"]
    stage, = step["stages"]
    assert stage["kind"] == "forward" and run["correction"] == "blend"
    dt = Q(decoded(step["dt_word"]))
    volume = list(map(Q, run["reference_volumes"]))
    gamma = Q(3, 2)
    means = list(map(exact_words, stage["input_words"]))
    proof = stage["face_blend_checks"]
    old = list(map(exact_words, proof["low_state_words"]))
    corrections = []
    factors = []
    for owner, neighbor, transfer_key in ((1, 2, "applied_words"), (2, 3, "high_words")):
        face, = (face for face in stage["interior"]
                 if (face["owner"]["cell"], face["neighbor"]) == (owner, neighbor))
        index = face["face"]
        transfer = proof["interior"][index]
        low, chosen = map(exact_words, (transfer["low_words"], transfer[transfer_key]))
        delta = tuple(new - prev for new, prev in zip(chosen, low, strict=True))
        bounds = audit_sum((Q(1, 2), audit_pair(gamma, means[cell], delta))
                           for cell in (owner, neighbor))
        corrections.append((delta, bounds))
        factors.append(Q(transfer["factor"]))
    assert factors == [Q(16726991, 16777216), Q(7037719, 8388608)]
    probe, = (probe for probe in proof["probes"]
              if probe["kind"] == "interior" and probe["face"] == index)
    assert probe["trials"][0] == {"factor": "1", "refusal": "blend-entropy-budget-exceeded"}

    def compare(cell, signed):
        scale = dt / volume[cell]
        updated = tuple(value - scale * sum(sign * delta[k] for sign, (delta, _) in signed)
                        for k, value in enumerate(old[cell]))
        assert updated[0] > 0 and pressure(gamma, updated) > 0
        return audit_sum(((1, audit_eta(gamma, (1,), (updated,))),
                          (-1, audit_eta(gamma, (1,), (old[cell],))),
                          *((sign * scale, bounds) for sign, (_, bounds) in signed)))

    first, second = corrections
    isolated = {f"{edge}:{cell}": compare(cell, ((sign, correction),))
                for edge, correction in enumerate(corrections, 1)
                for cell, sign in ((edge, 1), (edge + 1, -1))}
    joint = {cell: compare(cell, signed) for cell, signed in
             ((1, ((1, first),)), (2, ((-1, first), (1, second))), (3, ((-1, second),)))}
    assert all(upper < 0 for _, upper in isolated.values())
    assert joint[2][0] > 0 and joint[1][1] < 0 and joint[3][1] < 0
    return index, {
        "isolated_residuals": {key: list(map(str, bounds)) for key, bounds in isolated.items()},
        "joint_residuals": {str(cell): list(map(str, bounds)) for cell, bounds in joint.items()},
        "accepted_factors": list(map(str, factors)),
        "refused_trial": probe["trials"][0],
    }


def add_flow(residual, owner, transfer, sign):
    for k, value in enumerate(transfer):
        residual[owner][k] += sign * value


def inspect(case, trace):
    run = trace["run"]
    assert run["correction"] == "blend"
    volume = list(map(Q, run["reference_volumes"]))
    gamma = Q(case["model"]["gamma"])
    chosen = []
    obstructed = []
    for step in run["steps"]:
        dt = Q(decoded(step["dt_word"]))
        for stage in step["stages"]:
            if stage["kind"] != "forward":
                continue
            means = list(map(exact_words, stage["input_words"]))
            proof = stage["face_blend_checks"]
            old = list(map(exact_words, proof["low_state_words"]))
            new = list(map(exact_words, stage["output_words"]))
            assert stage["output_words"] == proof["candidate_words"]
            fallback = proof["global_fallback_comparison"]
            if proof["high_refusal"] is not None:
                assert fallback["selected"] == "first-order"
                assert fallback["output_words"] == proof["low_state_words"]
            else:
                assert fallback["selected"] == "high-order"
                assert fallback["output_words"] == stage["output_words"]
            lo_flow = [[Q(0)] * 4 for _ in means]
            hi_flow = [[Q(0)] * 4 for _ in means]
            difference = [[] for _ in means]
            for kind in ("interior", "boundary"):
                for face, entry in zip(stage[kind], proof[kind], strict=True):
                    owner = face["owner"]["cell"]
                    lo = exact_words(entry["low_words"])
                    hi = exact_words(entry["high_words"])
                    applied = exact_words(entry["applied_words"])
                    factor = Q(entry["factor"])
                    assert 0 <= factor <= 1
                    chosen.append(factor)
                    assert face["transfer_words"] == entry["applied_words"]
                    if factor == 1:
                        assert hi == applied
                    elif factor == 0:
                        assert lo == applied
                    else:
                        for l, h, v in zip(lo, hi, applied, strict=True):
                            close(float(v), float(l + factor * (h - l)), "oriented blended transfer")
                    add_flow(lo_flow, owner, lo, 1)
                    add_flow(hi_flow, owner, applied, 1)
                    delta = tuple(v - l for v, l in zip(applied, lo, strict=True))
                    if kind == "boundary":
                        difference[owner].append((1, audit_pair(gamma, means[owner], delta)))
                        continue
                    neighbor = face["neighbor"]
                    add_flow(lo_flow, neighbor, lo, -1)
                    add_flow(hi_flow, neighbor, applied, -1)
                    for i in (owner, neighbor):
                        bounds = audit_pair(gamma, means[i], delta)
                        difference[owner].append((Q(1, 2), bounds))
                        difference[neighbor].append((-Q(1, 2), bounds))
                    direction = tuple(h - l for h, l in zip(hi, lo, strict=True))
                    face_gradient = [(Q(1, 2), audit_pair(gamma, means[i], direction)) for i in (owner, neighbor)]
                    owner_test = audit_sum((*face_gradient, (-1, audit_pair(gamma, old[owner], direction))))
                    neighbor_test = audit_sum(((1, audit_pair(gamma, old[neighbor], direction)),
                                               *((-w, box) for w, box in face_gradient)))
                    obstructed.append(max(owner_test[0], neighbor_test[0]))
            for i, initial in enumerate(means):
                for actual, flows in ((old[i], lo_flow), (new[i], hi_flow)):
                    for v, m, flow in zip(actual, initial, flows[i], strict=True):
                        close(float(v), float(m - dt * flow / volume[i]), "candidate state")
                lower = audit_eta(gamma, (1,), (old[i],))
                higher = audit_eta(gamma, (1,), (new[i],))
                terms = [(1, higher), (-1, lower)]
                terms.extend((dt * factor / volume[i], bounds) for factor, bounds in difference[i])
                receipt = proof["local_comparison"][i]
                if receipt["kind"] == "identity":
                    assert lo_flow[i] == hi_flow[i] and old[i] == new[i]
                    with_identity = {(factor, bounds) for factor, bounds in difference[i] if bounds != (0, 0)}
                    assert not with_identity
                else:
                    check_enclosed(receipt["residual"], audit_sum(terms))
    return chosen, obstructed

def check_install(install, target):
    cases = install / "share" / "cfdlean" / "f9"
    for dimension, name, _ in BLEND_CASES:
        case = cases / f"{name}.json"
        binary = install / "bin" / f"fv{dimension}d"
        work = target / name
        work.mkdir(parents=True)
        run = partial(invoke, binary, work, deadline=monotonic() + 600)
        directory = work / "run"
        config = json.loads(case.read_bytes())
        assert run(case, "--output", directory)["status"] == "complete"
        trace = directory / "f9-trace.json"
        report = json.loads(trace.read_bytes())
        result = report["run"]
        assert result["case_sha256"] == digest_path(case)
        assert result["executable_sha256"] == digest_path(binary)
        factors, obstructed = inspect(config, report)
        assert factors and obstructed
        assert run(case, "--f9-verify", directory)["status"] == "verified"
        if name == "f9-blend-periodic-line":
            changed = copy.deepcopy(report)
            stage = changed["run"]["steps"][0]["stages"][0]
            transfer = stage["face_blend_checks"]["interior"][0]
            transfer["factor"] = "1" if transfer["factor"] == "0" else "0"
            changed["trace_sha256"] = hashlib.sha256(canonical(changed["run"])).hexdigest()
            trace.write_bytes(canonical(changed))
            assert run(case, "--f9-verify", directory, status=2)["reason"] == "f9-stage-ledger-mismatch"
            trace.write_bytes(canonical(report))
        checked = ["shared-face-factor", "simultaneous-cell-budget", "realized-transfer"]
        if name == "f9-blend-periodic-line":
            checked.append("changed-trace-word")
        (work / "receipt.json").write_bytes(canonical({
            "case": name, "trace_sha256": report["trace_sha256"], "case_sha256": digest_path(case),
            "executed_selectors": executed_keys(config, report, decoded), "checked_controls": checked,
            "executable_sha256": digest_path(binary), "selected_factors": len(factors),
            "zero_factors": sum(value == 0 for value in factors),
            "positive_tangents": sum(value > 0 for value in obstructed),
        }))
