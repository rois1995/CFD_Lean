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


def check_inherited_residual(receipt, independent, exact):
    if receipt.get("witness") == "exact-identity":
        assert exact, "inherited identity premises"
        assert set(receipt) == {"lower", "upper", "precision_bits", "witness", "identity_id"}
        assert receipt["identity_id"] == "same-entropy-record"
        assert receipt["precision_bits"] is None and bound(receipt) == (0, 0)
    else:
        assert not exact, "missing inherited identity"
        if "residual" in receipt:
            assert set(receipt) == {"precision_bits", "residual"}
            assert receipt["precision_bits"] in (160, 320, 640, 1024)
            receipt = receipt["residual"]
            assert set(receipt) == {"lower", "upper"}
        elif "witness" in receipt:
            assert set(receipt) == {"lower", "upper", "precision_bits", "witness", "identity_id"}
            assert receipt["witness"] == "outward-interval" and receipt["identity_id"] is None
            assert receipt["precision_bits"] in (160, 320, 640, 1024)
        else:
            assert set(receipt) == {"lower", "upper"}
    check_enclosed(receipt, independent)


def check_forward(stage, volume, gamma, dt, inherited=None):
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
    identities = []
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
        exact_samples = sum(weights) == 1 and all(exact_words(point) == exact_means[i] for point in points)
        if inherited is None:
            assert selected["budget_check"] is None
        else:
            previous_ceilings, previous_identities = inherited
            radial_residual = audit_sum(((1, audit_sum(terms)), (-1, previous_ceilings[i])))
            assert selected["budget_check"] is not None
            check_inherited_residual(selected["budget_check"], radial_residual,
                                     exact_samples and previous_identities[i] == exact_means[i])
        terms.extend((-dt * factor / v, bounds) for factor, bounds in outward[i])
        ceiling = audit_sum(terms)
        output = stage["output_words"][i]
        residual = audit_sum(((1, state_entropy(gamma, output)), (-1, ceiling)))
        receipt = row["budget_residual"]
        assert row["precision_bits"] == receipt["precision_bits"]
        exact = exact_words(output) == exact_means[i] and exact_samples and multiplier[i] == 0
        assert receipt["witness"] in ("outward-interval", "exact-identity")
        check_inherited_residual(receipt, residual, exact)
        ceilings.append(ceiling)
        identities.append(exact_means[i] if exact else None)
    return (ceilings, identities), factors


def inspect(case, result):
    volume = list(map(Q, result["reference_volumes"]))
    gamma = Q(case["model"]["gamma"])
    initial = result["initial_words"]
    previous = ([state_entropy(gamma, words) for words in initial], list(map(exact_words, initial)))
    inherited = None
    all_factors = []
    for step in result["steps"]:
        dt = Q(decoded(step["dt_word"]))
        accepted = {}
        input_words = initial
        for stage in step["stages"]:
            label = stage["label"]
            if stage["kind"] == "forward":
                assert stage["input_words"] == input_words, "inherited parent words"
                parent_budget = inherited if label == 0 else accepted[0 if label == 1 else 2]
                accepted[label], factors = check_forward(stage, volume, gamma, dt, parent_budget)
                all_factors.extend(factors)
            else:
                if case["time"]["integrator"] == "ssprk2":
                    a, b, parent = Q(1, 2), Q(1, 2), 1
                elif label == 2:
                    a, b, parent = Q(3, 4), Q(1, 4), 1
                else:
                    assert label == 4
                    a, b, parent = Q(1, 3), Q(2, 3), 3
                left_bounds, left_ids = previous
                right_bounds, right_ids = accepted[parent]
                ceilings, identities = [], []
                for row, words, left, right, left_id, right_id in zip(
                        stage["epo_stage_checks"], stage["output_words"], left_bounds, right_bounds,
                        left_ids, right_ids, strict=True):
                    ceiling = audit_sum(((a, left), (b, right)))
                    residual = audit_sum(((1, state_entropy(gamma, words)), (-1, ceiling)))
                    output = exact_words(words)
                    exact = left_id == right_id == output
                    receipt = row["budget_residual"]
                    check_inherited_residual(receipt, residual, exact)
                    if exact:
                        assert row["precision_bits"] is None
                    else:
                        assert row["precision_bits"] in (160, 320, 640, 1024)
                    identities.append(output if exact else None)
                    ceilings.append(ceiling)
                accepted[label] = ceilings, identities
            input_words = stage["output_words"]
        previous = accepted[stage["label"]]
        initial = input_words
        inherited = previous
    return all_factors


def reject_forged_inherited_identity(config, trace, replay):
    exact_zero = {"lower": "0/1", "upper": "0/1", "precision_bits": None,
                  "witness": "exact-identity", "identity_id": "same-entropy-record"}
    original = trace.read_bytes()
    integrator = config["time"]["integrator"]
    mutations = ("parent", "sample", "weight", "forged-radial") if integrator == "fe" else ("forged-blend",)
    for mutation in mutations:
        changed = json.loads(original)
        run = changed["run"]
        stage = run["steps"][1]["stages"][0]
        expected = "inherited identity premises"
        plateau, outlet = 0, len(stage["input_words"]) - 1
        assert stage["epo_factors"][plateau]["budget_check"] == exact_zero
        assert all(exact_words(point) == exact_words(stage["input_words"][outlet])
                   for point in point_words(stage, outlet))
        if mutation == "parent":
            words = stage["input_words"][plateau]
            words[0] = str(int(words[0]) + 1)
            expected = "inherited parent words"
        elif mutation == "sample":
            for key in ("raw_column_samples", "column_samples"):
                words = stage[key][plateau][0]["left_words"]
                words[0] = str(int(words[0]) + 1)
        elif mutation == "weight":
            weights = stage["sample_observations"][plateau]["sample_weights"]
            margins = stage["epo_stage_checks"]["cells"][plateau]["subcell_margins"]
            assert sum(map(Q, weights)) == 1
            weights[0] = str(Q(weights[0]) + Q(1, 4))
            margins[0] = str(Q(margins[0]) + Q(run["reference_volumes"][plateau]) / 4)
        elif mutation == "forged-radial":
            row = stage["epo_factors"][outlet]
            parent = run["steps"][0]["stages"][0]["epo_stage_checks"]["cells"][outlet]
            assert parent["budget_residual"]["witness"] == "outward-interval"
            assert row["budget_check"]["residual"] == {"lower": "0", "upper": "0"}
            row["budget_check"] = exact_zero
        else:
            stages = run["steps"][0]["stages"]
            assert stages[0]["input_words"][outlet] == stages[1]["output_words"][outlet] == stages[2]["output_words"][outlet]
            parent = stages[1]["epo_stage_checks"]["cells"][outlet]
            assert parent["budget_residual"]["witness"] == "outward-interval"
            row = stages[2]["epo_stage_checks"][outlet]
            assert row["budget_residual"] == {"lower": "0", "upper": "0"}
            row.update(budget_residual=exact_zero, precision_bits=None)
        try:
            inspect(config, run)
        except AssertionError as error:
            assert str(error) == expected, (mutation, str(error))
        else:
            raise AssertionError(f"independent EPO audit accepted {mutation}")
        changed["trace_sha256"] = hashlib.sha256(canonical(run)).hexdigest()
        trace.write_bytes(canonical(changed))
        try:
            assert replay()["reason"] == "f9-stage-ledger-mismatch", mutation
        finally:
            trace.write_bytes(original)


def check_inherited_trajectories(install, target):
    from check_f9_affine_open import replay_full_receipt
    from check_f9_schedule_routes import check_clocks

    staged = install / "share" / "cfdlean" / "f9"
    ordinary, compact = "f9-stage-v1", "f9-stage-compact-v1"
    rows = (
        (1, "f9-epo-outlet-equality", "fe", False, (ordinary,)),
        (1, "f9-epo-outlet-equality", "ssprk2", False, (ordinary,)),
        (1, "f9-epo-muscl-line", "ssprk2", True, (ordinary, compact)),
        (1, "f9-epo-muscl-line", "ssprk3", False, (ordinary, compact)),
        (2, "f9-epo-periodic-affine", "ssprk3", False, (compact,)),
    )
    for dimension, name, integrator, adaptive, profiles in rows:
        case = json.loads((staged/f"{name}.json").read_bytes())
        initial = case["initial_condition"]
        if "density" in initial:
            initial.update(density="1", velocity="1/4" if dimension == 1 else ["0","0"],
                           sampling={"kind":"center"})
        if adaptive:
            case["time"] = {"policy":"adaptive", "cfl":1/512, "final_time":1/2048}
        else:
            case["time"] = {"policy":"fixed", "steps":2, "dt":1/4096}
        case["time"].update(integrator=integrator, cfl_max=1/8)
        prior = None
        for profile in profiles:
            case["evidence"] = {"kind":profile}
            work = target/f"{name}-{integrator}-{profile}"
            work.mkdir(parents=True)
            source, output = work/"case.json", work/"run"
            source.write_bytes(canonical(case))
            binary = install/"bin"/f"fv{dimension}d"
            assert invoke(binary,work,source,"--output",output)["status"] == "complete"
            _, full = replay_full_receipt(binary,work,source,output,profile)
            run = full["run"]
            inspect(case,run)
            check_clocks(case,run,check_exterior=False)
            steps = run["steps"]
            assert len(steps) >= 2
            for step in steps[1:]:
                assert any(row["budget_check"].get("identity_id") == "same-entropy-record"
                           for row in step["stages"][0]["epo_factors"])
            if integrator != "fe":
                assert any(row["budget_residual"].get("identity_id") == "same-entropy-record"
                           for step in steps for stage in step["stages"] if stage["kind"] == "blend"
                           for row in stage["epo_stage_checks"])
            if name == "f9-epo-outlet-equality":
                reject_forged_inherited_identity(
                    case, output/"f9-trace.json",
                    lambda: invoke(binary, work, source, "--f9-verify", output, status=2),
                )
            if prior is not None:
                assert prior == steps
            prior = steps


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
    check_inherited_trajectories(install, target/"inherited-epo")
