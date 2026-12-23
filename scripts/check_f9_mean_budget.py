"""Independently diagnose a frozen A18 mean refusal using the emitted operands."""

from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from check_f8_installed import audit_eta, audit_pair, audit_sum, check_branch, decode, exact_words, flux_oracle, physical, pressure, word
from check_f9_epo import nodal_terms, normal_momentum
from check_f9_installed import MEAN_BUDGET_FIXTURES, MEAN_BUDGET_REFUSAL_KIND, canonical, digest_path
from check_f9_reconstruction_blend import weak_pair_multiplier


PIN_FILE = Path(__file__).resolve().parents[1] / "specifications/fixtures/f09/mean-budget-archive-pins.json"


def admissible(gamma, state):
    return state[0] > 0 and pressure(gamma, state) > 0


def entropy(gamma, state):
    return audit_eta(gamma, (1,), (state,))


def expected_line_incidence(cell, count):
    interior = []
    if cell:
        interior.append(("interior", cell - 1, True))
    if cell < count - 1:
        interior.append(("interior", cell, False))
    if cell in (0, count - 1):
        interior.append(("boundary", int(cell > 0), False))
    return interior


def audit_incidence(case, gamma, cell, state, row):
    area = exact_words(row["area_words"])
    transfer = exact_words(row["state_transfer_words"])
    direction = -1 if row["incoming"] else 1
    face = row["face"]
    kind = row["entropy_kind"]
    if row["kind"] == "interior":
        assert (row["owner"], row["neighbor"]) == (face, face + 1)
        assert area == (1, 0) and kind == "nodes"
        assert (row["neighbor"] if row["incoming"] else row["owner"]) == cell
    else:
        assert row["owner"] == cell and not row["incoming"]
        patch = case["boundary_condition"]["patches"][face]
        assert row["patch"] == patch["name"] == case["mesh"]["patches"][face]
        assert area == (2*face - 1, 0) == tuple(map(Q, row["area"]))
        samples = {name: Q(value) for name, value in patch.get("fields", {}).items()}
        samples.setdefault("vy", Q(0))
        regime, = row["regimes"]
        check_branch(gamma, area, state, patch, samples, regime)
        if regime in ("far-field", "copy-owner"):
            assert kind == "nodes"
        else:
            assert kind in ("zero-direct", "direct")
        if regime == "supersonic-inflow":
            assert transfer == flux_oracle(gamma, area, state, regime, samples)
    if kind == "nodes":
        weighted = []
        multipliers = []
        for node in row["entropy_nodes"]:
            native = node["native"]
            left, right = (exact_words(native[f"{key}_words"]) for key in ("left", "right"))
            assert left == tuple(map(Q, node["left"])) and right == tuple(map(Q, node["right"]))
            assert admissible(gamma, left) and admissible(gamma, right)
            weight, rate = exact_words([native["weight_word"], native["coefficient_word"]])
            assert weight == Q(node["weight"]) and rate == Q(node["coefficient"]) and rate > 0
            assert area == tuple(map(Q, node["area"])) and weight == 1
            if row["kind"] == "boundary":
                assert left == state
            weighted.extend(nodal_terms(gamma, area, weight, rate, left, right))
            multipliers.append(weak_pair_multiplier(state, left, right, area, weight))
        assert len(row["entropy_nodes"]) == 1
        box = audit_sum(weighted)
        multiplier = None if None in multipliers else sum(multipliers)
    else:
        assert row["kind"] == "boundary" and not row["entropy_nodes"]
        is_zero = state[0] == 1 and pressure(gamma, state) == 1 and transfer == physical(gamma, area, state)
        assert (kind == "zero-direct") == is_zero
        box = ((Q(0), Q(0)) if is_zero else
               audit_sum(((1, audit_pair(gamma, state, transfer)),), -(gamma - 1)*normal_momentum(state, area)))
        multiplier = Q(0) if is_zero else None
    return tuple(direction*x for x in transfer), (direction, box), None if multiplier is None else direction*multiplier


def audit_rungs(rungs, reason, independent):
    assert [row["precision_bits"] for row in rungs] == [160, 320, 640, 1024][:len(rungs)]
    assert rungs
    for index, row in enumerate(rungs):
        if row["decision"] == "evaluation-error":
            assert "residual" not in row and row["interval_error"]
            continue
        lo, hi = (Q(row["residual"][key]) for key in ("lower", "upper"))
        assert lo <= hi and lo <= independent[1] and independent[0] <= hi
        if row["decision"] == "positive":
            assert 0 < lo and index == len(rungs) - 1 and "inconclusive" not in reason
        else:
            assert row["decision"] == "touches-zero" and lo <= 0 < hi
    if "inconclusive" in reason:
        assert len(rungs) == 4 and rungs[-1]["decision"] != "positive"
    else:
        assert rungs[-1]["decision"] == "positive"


def sign(interval):
    lower, upper = interval
    if lower == upper == 0:
        return "zero"
    if lower > 0:
        return "positive"
    if upper < 0:
        return "negative"
    return "inconclusive"


def check_uniform_step(case, observation, dt, volume, exact_volume):
    mesh = case["mesh"]
    if "grading" in mesh:
        assert mesh["grading"] == {"kind": "geometric", "ratio": 1}
    assert dt == Q(case["time"]["dt"]) > 0
    assert volume == exact_volume == (Q(mesh["right"]) - Q(mesh["left"])) / mesh["cells"] > 0


def audit_operands(case, refusal, observation, *, grid_check=check_uniform_step, site=None):
    assert observation["dimension"] == 1 and case["mesh"]["kind"] == "bounded-1d"
    mesh = case["mesh"]
    cell = observation["cell"]
    states = list(map(exact_words, observation["input_words"]))
    assert len(states) == mesh["cells"] and cell == refusal.get("cell", refusal["incidence"])
    gamma = Q(observation["gamma"])
    assert gamma == Q(case["model"]["gamma"]) > 1
    dt, volume = exact_words((observation["dt_word"], observation["native_volume_word"]))
    exact_volume = Q(observation["exact_volume"])
    grid_check(case, observation, dt, volume, exact_volume)
    assert observation["all_input_means_admissible"] and all(admissible(gamma, state) for state in states)
    output = exact_words(observation["output_words"])
    assert observation["output_admissible"] and admissible(gamma, output)
    mean = states[cell]
    if site is None:
        site = observation["weak_mean_site"]
    assert site == {"epo": "epo-forward", "blend": "classic-low",
                    "blend-reconstruction": "reconstruction-low-weak"}[case["scheme"]["correction"]]
    points = list(map(exact_words, observation["sample_words"]))
    weights = list(map(Q, observation["sample_weights"]))
    assert len(points) == 2 and weights == [Q(1, 2)]*2
    assert all(admissible(gamma, point) for point in points)
    if site == "classic-low":
        assert all(point == mean for point in points)
    incidences = observation["incidences"]
    assert [(row["kind"], row["face"], row["incoming"]) for row in incidences] == expected_line_incidence(cell, len(states))
    data = [audit_incidence(case, gamma, cell, mean, row) for row in incidences]
    native_sum = [0.0] * len(mean)
    for row in incidences:
        for index, value in enumerate(map(decode, row["state_transfer_words"])):
            if row["incoming"]:
                native_sum[index] -= value
            else:
                native_sum[index] += value
    scale = decode(observation["dt_word"]) / decode(observation["native_volume_word"])
    reproduced = [word(decode(state) - scale*net) for state, net in
                  zip(observation["input_words"][cell], native_sum, strict=True)]
    assert reproduced == observation["output_words"], "native update or incidence binding"
    outward = tuple(map(sum, zip(*(item[0] for item in data), strict=True)))
    input_entropy = audit_eta(gamma, weights, points)
    categories = {}
    for kind in ("interior", "boundary"):
        categories[kind] = audit_sum(data[i][1] for i, row in enumerate(incidences) if row["kind"] == kind)
    budget = audit_sum(((1, input_entropy), (-dt/exact_volume, categories["interior"]),
                        (-dt/exact_volume, categories["boundary"])))

    def advance(space):
        return tuple(value - dt*flux/space for value, flux in zip(mean, outward, strict=True))

    ideal, exact_geometry = advance(volume), advance(exact_volume)
    assert admissible(gamma, ideal) and admissible(gamma, exact_geometry)
    multiplier = None if any(item[2] is None for item in data) else sum(item[2] for item in data)
    sample_multiplier = sum(weights) if all(point == mean for point in points) else None

    def equality(state):
        checks = ((state == mean, "output-equals-mean"), (len(points) == len(weights), "sample-count"),
                  (sample_multiplier == 1, "sample-multiplier"), (multiplier == 0, "flux-multiplier"))
        failed = next((name for value, name in checks if not value), None)
        return {"status": "true" if failed is None else "false", "first_failed": failed,
                "same_mean": state == mean, "matching_sample_count": len(points) == len(weights),
                "sample_multiplier": sample_multiplier, "flux_multiplier": multiplier}

    native_identity = dict(observation["identity"])
    ideal_identity = {"status": "not-tested"}
    if site != "classic-low":
        for key in ("sample_multiplier", "flux_multiplier"):
            if native_identity[key] is not None:
                native_identity[key] = Q(native_identity[key])
        assert native_identity == equality(output)
        ideal_identity = equality(ideal)
    else:
        assert native_identity == ideal_identity

    h_native, h_ideal, h_geometry = (entropy(gamma, state) for state in (output, ideal, exact_geometry))
    residual = audit_sum(((1, h_native), (-1, budget)))
    audit_rungs(observation["rungs"], refusal["reason"], residual)
    ideal_residual = (Q(0), Q(0)) if ideal_identity["status"] == "true" else audit_sum(((1, h_ideal), (-1, budget)))
    update = (Q(0), Q(0)) if output == ideal else audit_sum(((1, h_native), (-1, h_ideal)))
    geometry = (Q(0), Q(0)) if ideal == exact_geometry else audit_sum(((1, h_ideal), (-1, h_geometry)))
    return {"weak_mean_site": site, "cell": cell, "current_budget": budget,
            "native_residual": residual, "rational_update_residual": ideal_residual,
            "update_rounding": update, "volume_geometry": geometry,
            "internal_entropy_flux": categories["interior"], "external_entropy_flux": categories["boundary"],
            "signs": {"native_residual": sign(residual), "rational_update_residual": sign(ideal_residual),
                      "update_rounding": sign(update), "volume_geometry": sign(geometry)},
            "rational_identity": ideal_identity}


def diagnose(case_path, binary, sidecar, artifact):
    raw = json.loads(sidecar.read_bytes())
    assert set(raw) == {"kind", "schema_version", "guarantee", "refusal_evidence", "refusal_evidence_sha256"}
    payload = raw["refusal_evidence"]
    assert set(payload) == {"profile", "case_sha256", "executable_sha256", "time_word", "refusal", "site",
                            "pass", "branch", "pair", "mean_budget"}
    frozen = json.loads(PIN_FILE.read_bytes())[artifact]
    assert raw["kind"] == MEAN_BUDGET_REFUSAL_KIND and raw["schema_version"] == 1 and raw["guarantee"] is False
    assert sha256(canonical(payload)).hexdigest() == raw["refusal_evidence_sha256"]
    assert digest_path(case_path) == payload["case_sha256"] == frozen["case_sha256"]
    assert digest_path(binary) == payload["executable_sha256"]
    assert payload["pair"] is None
    expected = frozen["historical_receipt_refusal"]
    original = expected["stdout"]
    assert payload["profile"] == original["kind"]
    assert payload["refusal"] == ({key: original[key] for key in (
        "reason", "status", "step", "fe_label", "incidence", "external")} | {"exit_code": expected["exit_code"]})
    assert exact_words([payload["time_word"]]) == (Q(0),)
    return audit_operands(json.loads(case_path.read_bytes()), payload["refusal"], payload["mean_budget"])


def native_command(binary, target, args, expected_exit, name):
    process = subprocess.run([str(binary), *map(str, args)], cwd=target, capture_output=True,
                             timeout=600, check=False)
    (target / f"{name}.stdout").write_bytes(process.stdout)
    (target / f"{name}.stderr").write_bytes(process.stderr)
    (target / f"{name}.exit").write_text(f"{process.returncode}\n")
    if process.returncode != expected_exit:
        raise ValueError(f"{name}: expected exit {expected_exit}, got {process.returncode}")
    return process.stdout


def reject_sidecar_mutations(case, binary, target, sidecar, artifact):
    original = json.loads(sidecar.read_bytes())
    # All mutations are rehashed. Their rejection cannot rely on stale envelope hashes.
    edits = (
        lambda body: body.update(executable_sha256="0"*64),
        lambda body: body.update(profile="f9-stage-v1"),
        lambda body: body.update(time_word=word(1.0)),
        lambda body: body["mean_budget"].update(cell=2),
        lambda body: body["mean_budget"]["incidences"].reverse(),
        lambda body: body["mean_budget"]["sample_weights"].__setitem__(0, "0"),
        lambda body: body["mean_budget"]["incidences"][0]["state_transfer_words"].__setitem__(0, word(100.0)),
        lambda body: body.pop("mean_budget"),
    )
    if artifact == "17624343179":
        edits += (lambda body: next(row for row in body["mean_budget"]["incidences"]
                                    if row["kind"] == "boundary").update(patch="east"),)
    for index, edit in enumerate(edits):
        changed = deepcopy(original)
        body = changed["refusal_evidence"]
        edit(body)
        changed["refusal_evidence_sha256"] = sha256(canonical(body)).hexdigest()
        path = target / f"bad-operand-{index}.json"
        path.write_bytes(canonical(changed))
        try:
            diagnose(case, binary, path, artifact)
        except (AssertionError, KeyError, ValueError):
            continue
        raise AssertionError(f"diagnostic accepted rehashed mutation {index}")


def check_install(install, target):
    binary = install / "bin/fv1d"
    fixtures = install / "share/cfdlean/f9"
    pins = json.loads(PIN_FILE.read_bytes())
    target.mkdir(parents=True)
    (target / "fv1d.sha256").write_text(digest_path(binary) + "\n")
    for artifact, fixture in MEAN_BUDGET_FIXTURES.items():
        case = fixtures / f"{fixture}.json"
        assert digest_path(case) == pins[artifact]["case_sha256"]
        work = target / str(artifact)
        work.mkdir()
        refusal = pins[artifact].get("historical_receipt_refusal")
        exit_code = 0 if refusal is None else refusal["exit_code"]
        sidecar = work / "refusal.json"
        off, on = work / "flag-off", work / "flag-on"
        plain_args = ("--case", case, "--output", off)
        recorded_args = ("--case", case, "--output", on, "--f9-refusal-evidence", sidecar)
        plain = native_command(binary, work, plain_args, exit_code, "flag-off")
        recorded = native_command(binary, work, recorded_args, exit_code, "flag-on")
        if refusal is None:
            trace = on / "f9-trace.json"
            assert trace.read_bytes() == (off / trace.name).read_bytes() and not sidecar.exists()
            verdict = native_command(binary, work, ("--case", case, "--f9-verify", on), 0, "replay")
            assert json.loads(verdict)["status"] == "verified"
            continue

        assert plain == recorded and json.loads(recorded) == refusal["stdout"]
        result = diagnose(case, binary, sidecar, artifact)
        (work / "independent-mean-budget.json").write_text(json.dumps(result, default=str, indent=2) + "\n")
        reject_sidecar_mutations(case, binary, work, sidecar, artifact)
        masquerading = work / "sidecar-as-trajectory"
        masquerading.mkdir()
        (masquerading / "f9-trace.json").write_bytes(sidecar.read_bytes())
        verdict = native_command(binary, work, ("--case", case, "--f9-verify", masquerading), 2, "wrong-report")
        assert json.loads(verdict)["reason"] == "f9-report-schema"


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--case", type=Path)
    parser.add_argument("--binary", type=Path)
    parser.add_argument("--sidecar", type=Path)
    parser.add_argument("--artifact", choices=("17623880996", "17624343179"))
    parser.add_argument("--install", type=Path)
    parser.add_argument("--evidence", type=Path)
    options = parser.parse_args()
    single = (options.case, options.binary, options.sidecar, options.artifact)
    if options.install and options.evidence and not any(single):
        check_install(options.install.resolve(), options.evidence.resolve())
    elif all(single) and not (options.install or options.evidence):
        print(json.dumps(diagnose(*single), default=str, indent=2))
    else:
        parser.error("select an installed check or supply the case, binary, sidecar and artifact")
