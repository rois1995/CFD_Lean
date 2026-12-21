"""Check common face factors and complete decoded entropy comparisons independently."""

import copy
import hashlib
import json
from fractions import Fraction as Q
from functools import partial
from time import monotonic

from check_f8_installed import audit_eta, audit_pair, audit_sum, exact_words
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
