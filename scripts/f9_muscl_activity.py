"""The paired nominal MUSCL activity obligation frozen in F9 amendment 8."""

from copy import deepcopy
from fractions import Fraction
from functools import cache
from hashlib import sha256
import json
from math import ceil

from check_f9_installed import canonical, decoded
from check_f9_reconstruction_blend import high_transfer_branches
from check_f9_schedule_routes import check_clocks


REGISTRY_SHA256 = "bd67ff54c036e3753183947819d8b316e4d0dade0ed22fd781f0b69f3a5093c4"
ROLES = ("original", "companion")
PLATEAU = "if x >= 3/8 and x < 5/8 then 9/8 else 1"
STAGE_CONTROLS = frozenset({
    "actual-probe-prefix", "changed-trace-word", "effective-slope", "insufficient-stencil",
    "mean-and-face-polynomial", "paired-entropy-transfer", "realized-transfer",
    "reconstruction-moment-budget", "rounded-tableau-ledger", "shared-face-factor", "stage-clock",
})


def eligible(case):
    scheme = case["scheme"]
    return (case["schema_version"] == 1 and "boundary_condition" in case
            and scheme.get("reconstruction") == "muscl" and scheme.get("limiter") != "none"
            and scheme.get("correction") == "blend-reconstruction"
            and case["time"]["integrator"] == "fe"
            and case["evidence"]["kind"] in {"f9-stage-v1", "f9-stage-compact-v1"})


def companion(case):
    assert eligible(case)
    candidate = deepcopy(case)
    initial = candidate["initial_condition"]["fields"]
    speed = Fraction(initial["vx"])
    assert initial["rho"] == PLATEAU and initial["p"] == 1
    assert speed in (0, Fraction(1, 4), 2) and case["model"]["gamma"] == 1.5
    initial["rho"] = "1+(x+x*x)/16"
    y = f"(x-({speed})*t)"
    for patch in candidate["boundary_condition"]["patches"]:
        fields = patch.get("fields", {})
        if "rho" in fields:
            fields["rho"] = f"1+({y}+{y}*{y})/16"
    return candidate


@cache
def registry(root):
    from f9_compiled_amendment_routes import installed_rows
    from f9_nominal_campaign import cases

    profiles = ("f9-stage-v1", "f9-stage-compact-v1")
    keys = {".".join((*row[:-1], profile))
            for row in installed_rows(root)
            if row[1] in {"bounded-1d", "bounded-1d-graded"}
            and row[5] == "muscl" and row[6] != "none"
            and row[7] == "blend-reconstruction" and row[9] == "fe"
            for profile in profiles}
    hash_state = sha256()
    covered = set()
    entries = {}
    for case, selectors in cases(keys, root):
        replacement = companion(case)
        original_hash = sha256(canonical(case)).hexdigest()
        assert original_hash not in entries and selectors <= keys
        record = {"historical_case_sha256": original_hash, "declared": sorted(selectors),
                  "companion_case_sha256": sha256(canonical(replacement)).hexdigest(),
                  "companion_case": replacement}
        hash_state.update(canonical(record) + b"\n")
        entries[original_hash] = record
        covered.update(selectors)
    if covered != keys or hash_state.hexdigest() != REGISTRY_SHA256:
        raise ValueError("nominal MUSCL activity registry does not match the frozen source census")
    return entries


def check_fe_clock(case, run, step, stage):
    check_clocks(case, run, check_exterior=False)
    assert (stage["kind"], stage["label"], decoded(stage["time_word"])) == ("forward", 0, 0)
    dt = decoded(step["dt_word"])
    time = case["time"]
    cfl_max = time.get("cfl_max", 1/8)
    rate = max(map(decoded, stage["cell_rate_words"]))
    assert 0 < dt and 0 <= rate and dt * rate <= cfl_max
    plans = run["reconstruction_blend_plans"]
    if "dt" in time:
        assert not plans and dt == time["dt"]
        return
    plan, = plans
    assert (plan["id"], plan["step"], plan["label"], decoded(plan["time_word"])) == (0, 0, 0, 0)
    assert plan["input_sha256"] == sha256(canonical(run["initial_words"])).hexdigest()
    rates = list(map(decoded, plan["rate_words"]))
    assert len(rates) == len(run["initial_words"]) and all(0 <= value for value in rates)
    initial_rate = max(rates)
    assert initial_rate > 0
    candidate_dt = time["cfl"] / initial_rate
    if time["policy"] == "adaptive":
        assert plan["kind"] == "adaptive-step" and dt == min(candidate_dt, time["final_time"])
    elif "steps" in time:
        assert plan["kind"] == "fixed-initial" and dt == candidate_dt
    else:
        final = time["final_time"]
        count = ceil(final / candidate_dt)
        assert plan["kind"] == "fixed-initial" and count == 1 and dt == final / count


def check_companion_fields(case, stage):
    speed = Fraction(case["initial_condition"]["fields"]["vx"])

    def check_fields(point, samples):
        x = Fraction(decoded(point[0]))
        expected = {"rho": 1 + (x + x*x)/16, "p": 1, "vx": speed, "vy": 0}
        for sample in samples:
            assert Fraction(decoded(sample["word"])) == expected[sample["field"]], "companion exterior field"

    for face in stage["boundary"]:
        for node in face["nodes"]:
            check_fields(node["point_words"], node["realized"]["samples"])
    for face in stage["reconstruction_blend"]["boundary"]:
        for endpoint in (face["low"], face["high"]):
            if endpoint["status"] == "available":
                for node in endpoint["node_records"]:
                    check_fields(node["site_word_pairs"], node["fields"])


def has_muscl_slope(stage):
    return any(row["left_words"] != stage["input_words"][i] or
               row["right_words"] != stage["input_words"][i]
               for axis in ("column_samples", "row_samples")
               for i, groups in enumerate(stage.get("raw_"+axis, stage[axis]))
               for row in groups)


def check_activity(role, case, trace, expected):
    from f9_batch_cases import check_grading

    assert role in ROLES and eligible(case)
    run = trace["run"]
    step, = run["steps"]
    stage, = step["stages"]
    check_fe_clock(case, run, step, stage)
    assert stage["input_words"] == run["initial_words"] and stage["output_words"] == run["final_words"]
    grading = case["mesh"].get("grading", {"kind": "uniform"})
    assert grading["kind"] in {"uniform", "widths"}
    check_grading(case, run, "widths-graded" if grading["kind"] == "widths" else "uniform")
    speed = Fraction(case["initial_condition"]["fields"]["vx"])
    assert abs(speed * Fraction(decoded(step["dt_word"]))) <= Fraction(1, 512)
    for centre, words in zip(run["mesh"]["centres"], run["initial_words"], strict=True):
        x = Fraction(decoded(centre[0]))
        if role == "original":
            rho = Fraction(9, 8) if Fraction(3, 8) <= x < Fraction(5, 8) else Fraction(1)
        else:
            rho = 1 + (x + x*x)/16
        expected_state = (rho, rho*speed, 0, 2 + rho*speed*speed/2)
        assert tuple(Fraction(decoded(word)) for word in words) == expected_state, "paired initial state"
    if role == "original":
        assert case["initial_condition"]["fields"]["rho"] == PLATEAU
        blend = stage["reconstruction_blend"]
        assert blend["interior"] and blend["boundary"]
        assert all(face["applied_transfer_words"] == face["low"]["transfer_words"]
                   for group in ("interior", "boundary") for face in blend[group]), "historical plateau transfer"
    else:
        assert case["initial_condition"]["fields"]["rho"] == "1+(x+x*x)/16"
        check_companion_fields(case, stage)
        assert has_muscl_slope(stage), "companion has no effective slope"
        assert {key.split(".")[3] for key in expected} <= high_transfer_branches(trace), (
            "a required branch has no high-order visit")


def check_pair_mutations(binary, target, case_path, output, native, full, expected):
    """Distinguish assigned case identity, exterior samples and actual activity."""
    from check_f9_installed import invoke
    from check_f9_reconstruction_blend import require_mutation_refusal
    from f9_affine_campaign import SCHEDULES

    fixed = ("euler.bounded-1d-graded.segment.far-field.rusanov.muscl.minmod."
             "blend-reconstruction.legacy.fe.fixed-dt.")
    if not any(key.startswith(fixed) for key in expected):
        return set()
    case = json.loads(case_path.read_bytes())
    wrong_clock = target/"changed-paired-clock.json"
    changed = case | {"time": SCHEDULES["cfl-fixed-final"] | {"integrator": "fe"}}
    wrong_clock.write_bytes(canonical(changed))
    assert invoke(binary, target, wrong_clock, "--f9-verify", output, status=2)["reason"] == "case-mismatch"

    altered = deepcopy(full)
    stage, = altered["run"]["steps"][0]["stages"]
    sample = stage["boundary"][0]["nodes"][0]["realized"]["samples"][0]
    assert sample["field"] == "rho"
    sample["word"] = str(int(sample["word"]) ^ 1)
    try:
        check_activity("companion", case, altered, expected)
    except AssertionError as error:
        assert str(error) == "companion exterior field"
    else:
        raise AssertionError("altered prescribed companion field was accepted")
    projected = deepcopy(native)
    if native["kind"] == "f9-stage-compact-v1":
        projected["run"]["steps"][0]["stages"][0]["regenerated_stage_sha256"] = sha256(canonical(stage)).hexdigest()
    else:
        projected = altered
    require_mutation_refusal(binary, target, case_path, output, projected)

    altered = deepcopy(full)
    blend = altered["run"]["steps"][0]["stages"][0]["reconstruction_blend"]
    for field in ("interior", "boundary"):
        for face in blend[field]:
            face["applied_transfer_words"] = face["low"]["transfer_words"]
    try:
        check_activity("companion", case, altered, expected)
    except AssertionError as error:
        assert str(error) == "a required branch has no high-order visit"
    else:
        raise AssertionError("positive factors with inactive transfers were credited")
    return {"paired-clock-mismatch", "paired-exterior-word", "paired-inactive-transfer"}
