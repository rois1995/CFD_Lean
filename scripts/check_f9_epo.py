"""Independently check the decoded state and entropy budgets of installed F9 EPO stages."""

import copy
import hashlib
import json
from fractions import Fraction as Q
from functools import partial
from time import monotonic

from check_f8_installed import audit_eta, audit_pair, audit_sum, exact_words, physical, pressure
from check_f9_installed import canonical, close, decoded, digest_path, invoke

from check_f9_reconstruction_blend import bound, weak_pair_multiplier
from f9_executed_keys import executed_keys


EPO_CASES = (
    (1, "f9-epo-outlet-equality", None),
    (1, "f9-epo-periodic-line", "f9-periodic-line"),
    (1, "f9-epo-muscl-line", "f9-periodic-line"),
    (2, "f9-epo-periodic-affine", "f9-periodic-affine"),
    (2, "f9-epo-physical-sheared", "f9-physical-graded-sheared"),
    (2, "f9-epo-muscl-sheared", "f9-physical-graded-sheared"),
)


def stage_cases(cases):
    for _, name, predecessor in EPO_CASES:
        if predecessor is None:
            continue
        config = json.loads((cases / f"{predecessor}.json").read_bytes())
        config["scheme"]["correction"] = "epo"
        if "-muscl-" in name:
            config["scheme"].pop("weno_epsilon", None)
            config["scheme"].update(reconstruction="muscl", limiter="vanleer")
        (cases / f"{name}.json").write_bytes(canonical(config))


def state_entropy(gamma, words):
    return audit_eta(gamma, (1,), (exact_words(words),))


def normal_momentum(u, area):
    return u[1] * area[0] + u[2] * area[1]


def nodal_terms(gamma, area, weight, rate, left, right):
    return (
        (weight * (normal_momentum(left, area) / left[0] + rate) / 2,
         audit_eta(gamma, (1,), (left,))),
        (weight * (normal_momentum(right, area) / right[0] - rate) / 2,
         audit_eta(gamma, (1,), (right,))),
    )


def point_words(stage, cell, prefix=""):
    for axis in ("column_samples", "row_samples"):
        rows = stage[prefix + axis]
        if rows:
            for group in rows[cell]:
                yield group["left_words"]
                if group["middle_words"] is not None:
                    yield group["middle_words"]
                yield group["right_words"]


def check_enclosed(box, independent):
    lower, upper = Q(box["lower"]), Q(box["upper"])
    assert lower <= upper <= 0
    assert lower <= independent[1] and independent[0] <= upper


def check_forward(stage, volume, gamma, dt):
    means = stage["input_words"]
    exact_means = list(map(exact_words, means))
    observed = stage["epo_stage_checks"]
    outward = [[] for _ in volume]
    multiplier = [Q(0) for _ in volume]

    def add_nodal(area, weight_word, rate_word, left_words, right_words, incidences):
        left, right = exact_words(left_words), exact_words(right_words)
        weight, rate = Q(decoded(weight_word)), Q(decoded(rate_word))
        pair = nodal_terms(gamma, area, weight, rate, left, right)
        for i, sign in incidences:
            outward[i].extend((sign * factor, bounds) for factor, bounds in pair)
            if multiplier[i] is not None:
                part = weak_pair_multiplier(exact_means[i], left, right, area, weight)
                multiplier[i] = None if part is None else multiplier[i] + sign * part

    for face in stage["interior"]:
        owner, neighbor = face["owner"]["cell"], face["neighbor"]
        area = exact_words(face["area_words"])
        for node in face["nodes"]:
            add_nodal(area, node["weight_word"], node["coefficient_word"], node["left_words"],
                      node["right_words"], ((owner, 1), (neighbor, -1)))
    direct = set()
    for face, exterior in zip(stage["boundary"], observed["exterior_words"], strict=True):
        owner = face["owner"]["cell"]
        area = exact_words(face["area_words"])
        if all(words is None for words in exterior):
            direct.add(owner)
            mean = exact_means[owner]
            transfer = exact_words(face["transfer_words"])
            if not (mean[0] == pressure(gamma, mean) == 1 and transfer == physical(gamma, area, mean)):
                multiplier[owner] = None
            pairing = audit_pair(gamma, mean, transfer)
            potential = (gamma - 1) * normal_momentum(mean, area)
            outward[owner].append((1, audit_sum(((1, pairing),), -potential)))
        else:
            for node, right in zip(face["nodes"], exterior, strict=True):
                add_nodal(area, node["weight_word"], node["realized"]["coefficient_word"],
                          node["owner_words"], right, ((owner, 1),))
    ceilings = []
    factors = []
    for i, (row, selected, report, v) in enumerate(zip(
            observed["cells"], stage["epo_factors"], stage["sample_observations"], volume, strict=True)):
        assert selected["cell"] == i and row["direct_boundary"] == (i in direct)
        points = list(point_words(stage, i))
        before = list(point_words(stage, i, "raw_"))
        weights = list(map(Q, report["sample_weights"]))
        factor = Q(selected["factor"])
        factors.append(factor)
        assert 0 <= factor <= 1
        assert 1 <= len(selected["trials"]) <= 25
        for raw, applied in zip(before, points, strict=True):
            if factor == 1:
                assert raw == applied
            else:
                for m, r, a in zip(means[i], raw, applied, strict=True):
                    close(decoded(a), decoded(m) + factor * (decoded(r) - decoded(m)), "radial sample")
        margins = [v * w for w in weights]
        for occurrence in row["subcell_occurrences"]:
            rate, weight = Q(occurrence["half_rate"]), Q(occurrence["weight"])
            assert 0 < rate and 0 < weight
            margins[occurrence["node"]] -= dt * weight * rate
        assert margins == list(map(Q, row["subcell_margins"]))
        assert all(margin >= 0 for margin in margins)
        terms = [(w, state_entropy(gamma, words)) for w, words in zip(weights, points, strict=True)]
        terms.extend((-dt * factor / v, bounds) for factor, bounds in outward[i])
        ceiling = audit_sum(terms)
        output = stage["output_words"][i]
        residual = audit_sum(((1, state_entropy(gamma, output)), (-1, ceiling)))
        receipt = row["budget_residual"]
        assert row["precision_bits"] == receipt["precision_bits"]
        exact = (exact_words(output) == exact_means[i] and len(weights) == len(points)
                 and sum(weights) == 1 and all(exact_words(point) == exact_means[i] for point in points)
                 and multiplier[i] == 0)
        if exact:
            assert receipt["identity_id"] == "same-entropy-record"
            assert receipt["witness"] == "exact-identity" and bound(receipt) == (0, 0)
        else:
            assert receipt["witness"] == "outward-interval" and bound(receipt)[1] <= 0
        check_enclosed(receipt, residual)
        ceilings.append(ceiling)
    return ceilings, factors


def inspect(case, result):
    volume = list(map(Q, result["reference_volumes"]))
    gamma = Q(case["model"]["gamma"])
    previous = [state_entropy(gamma, words) for words in result["initial_words"]]
    all_factors = []
    for step in result["steps"]:
        dt = Q(decoded(step["dt_word"]))
        accepted = {}
        for stage in step["stages"]:
            label = stage["label"]
            if stage["kind"] == "forward":
                accepted[label], factors = check_forward(stage, volume, gamma, dt)
                all_factors.extend(factors)
            else:
                if case["time"]["integrator"] == "ssprk2":
                    a, b, parent = Q(1, 2), Q(1, 2), 1
                elif label == 2:
                    a, b, parent = Q(3, 4), Q(1, 4), 1
                else:
                    assert label == 4
                    a, b, parent = Q(1, 3), Q(2, 3), 3
                accepted[label] = [audit_sum(((a, left), (b, right)))
                                   for left, right in zip(previous, accepted[parent], strict=True)]
                for row, words, ceiling in zip(stage["epo_stage_checks"], stage["output_words"],
                                               accepted[label], strict=True):
                    residual = audit_sum(((1, state_entropy(gamma, words)), (-1, ceiling)))
                    check_enclosed(row["budget_residual"], residual)
        previous = accepted[stage["label"]]
    return all_factors


def check_install(install, target):
    cases = install / "share" / "cfdlean" / "f9"
    for dimension, name, _ in EPO_CASES:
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
        assert result["correction"] == "epo"
        assert result["case_sha256"] == digest_path(case)
        assert result["executable_sha256"] == digest_path(binary)
        factors = inspect(config, result)
        assert any(factor > 0 for factor in factors)
        assert run(case, "--f9-verify", directory)["status"] == "verified"
        if name == "f9-epo-outlet-equality":
            assert all(factor == 1 for factor in factors)
            for key, reason in (("pressure", "entropy-budget-exceeded"), ("cfl", "epo-subcell-cfl-exceeded")):
                changed = copy.deepcopy(config)
                if key == "pressure":
                    changed["boundary_condition"]["patches"][1]["fields"]["p"] = 1.125
                else:
                    changed["time"].update(dt=1/64, cfl_max=0.4)
                damaged = work / f"{key}.json"
                damaged.write_bytes(canonical(changed))
                refusal = run(damaged, "--output", work / key, status=2)
                assert refusal["reason"] == reason
                assert refusal["incidence"] == (7 if key == "pressure" else 0)
                if key == "pressure":
                    updated_pressure = Q(1) + Q(255, 1048576)
                    assert -Q(1, 4096) < -(updated_pressure - 1)
        else:
            assert any(0 < factor < 1 for factor in factors)
        if name == "f9-epo-periodic-line":
            changed = copy.deepcopy(report)
            stage = changed["run"]["steps"][0]["stages"][0]
            rows = stage["epo_stage_checks"]["cells"]
            row = next(item for item in rows if item["budget_residual"]["witness"] == "outward-interval")
            genuine = copy.deepcopy(row)
            row["precision_bits"] = None
            row["budget_residual"] = {"lower": "0/1", "upper": "0/1", "precision_bits": None,
                                      "witness": "exact-identity", "identity_id": "same-entropy-record"}
            try:
                inspect(config, changed["run"])
            except AssertionError:
                pass
            else:
                raise AssertionError("independent EPO audit accepted a forged exact identity")
            changed["trace_sha256"] = hashlib.sha256(canonical(changed["run"])).hexdigest()
            trace.write_bytes(canonical(changed))
            assert run(case, "--f9-verify", directory, status=2)["reason"] == "f9-stage-ledger-mismatch"
            row.update(genuine)
            rows[0]["subcell_occurrences"].pop()
            changed["trace_sha256"] = hashlib.sha256(canonical(changed["run"])).hexdigest()
            trace.write_bytes(canonical(changed))
            assert run(case, "--f9-verify", directory, status=2)["reason"] == "f9-stage-ledger-mismatch"
            trace.write_bytes(canonical(report))
        checked = ["active-radial-factor"] if any(0 < factor < 1 for factor in factors) else []
        if name == "f9-epo-outlet-equality":
            checked.append("mean-over-budget")
        if name == "f9-epo-periodic-line":
            checked.extend(("changed-trace-word", "forged-exact-identity"))
        (work / "receipt.json").write_bytes(canonical({
            "case": name, "trace_sha256": report["trace_sha256"], "case_sha256": digest_path(case),
            "executed_selectors": executed_keys(config, report, decoded), "checked_controls": checked,
            "executable_sha256": digest_path(binary), "radial_factors": len(factors),
        }))
