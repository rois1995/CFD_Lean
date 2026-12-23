"""Paired MUSCL activity obligations for bounded lines in F9."""

from copy import deepcopy
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import accumulate
import json
from math import ceil

from check_f8_installed import word
from check_f9_installed import canonical, decoded, digest_path
from check_f9_reconstruction_blend import high_transfer_branches
from check_f9_schedule_routes import check_clocks


REGISTRY_SHA256 = "bd67ff54c036e3753183947819d8b316e4d0dade0ed22fd781f0b69f3a5093c4"
PRODUCER_REGISTRY_SHA256 = "fa8258d40cd9a41ad83b4578cdb10dde142ad73cd914139295bddb90b185f51f"
PRODUCER_ORACLE_SHA256 = "29eb768672eeb23fc23c7aca27167d6b86adcc2f4204ce6778f66411b31e160a"
ROLES = ("original", "companion")
PLATEAU = "if x >= 3/8 and x < 5/8 then 9/8 else 1"
STAGE_CONTROLS = frozenset({
    "actual-probe-prefix", "changed-trace-word", "effective-slope", "insufficient-stencil",
    "mean-and-face-polynomial", "paired-entropy-transfer", "realized-transfer",
    "reconstruction-moment-budget", "rounded-tableau-ledger", "shared-face-factor", "stage-clock",
})


def producer_refusal(case, pair, role, binary, exit_code, stdout):
    status = json.loads(stdout)
    if (status["kind"] != case["evidence"]["kind"] or status["schema_version"] != 1
            or status["guarantee"] is not False
            or status["status"] != {2: "refused", 3: "inconclusive", 4: "resource-exhausted"}.get(exit_code)):
        raise ValueError("foreign producer activity refusal")
    return {
        "kind": "f9-producer-muscl-refusal-v1", "guarantee": False,
        "pair": pair["original_sha256"], "role": role, "producer": pair["producer"],
        "case_sha256": pair[f"{role}_sha256"], "original_sha256": pair["original_sha256"],
        "companion_sha256": pair["companion_sha256"], "executable_sha256": digest_path(binary),
        "exit_code": exit_code, "stdout": stdout,
    }


def eligible(case):
    scheme = case["scheme"]
    return (case["schema_version"] == 1 and "boundary_condition" in case
            and scheme.get("reconstruction") == "muscl" and scheme.get("limiter") != "none"
            and scheme.get("correction") == "blend-reconstruction"
            and case["time"]["integrator"] == "fe"
            and case["evidence"]["kind"] in {"f9-stage-v1", "f9-stage-compact-v1"})


def producer_activity_recipe(recipe):
    return (len(recipe) == 11 and recipe[0] == "nominal.cases"
            and recipe[1] in {"bounded-1d", "bounded-1d-graded"}
            and recipe[3] == "muscl" and recipe[4] != "none"
            and recipe[5] == "blend-reconstruction" and recipe[7] == "fe")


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


@cache
def producer_registry(root):
    from f9_batch_cases import apply_producer_grading
    from f9_batch_plan import obligations
    from f9_nominal_campaign import cases

    compact = "f9-stage-compact-v1"
    records = {}
    hashed = sha256()
    for recipe, owned in sorted(obligations(root, "producer", "")):
        if not producer_activity_recipe(recipe):
            continue
        producer = recipe[-1]
        for profile in (compact, "f9-stage-v1"):
            credited = [key.removesuffix(compact)+profile for key in owned]
            nominal = {key.split("|",1)[1] for key in credited}
            (original, branch_keys), = cases(nominal, root)
            apply_producer_grading(original, producer)
            candidate = companion(original)
            original_hash = sha256(canonical(original)).hexdigest()
            declared = sorted(producer+"|"+key for key in branch_keys)
            assert set(credited) <= set(declared)
            assert original_hash not in records
            row = {
                "recipe": recipe, "producer": producer, "profile": profile,
                "credited_selectors": credited, "role_validation_selectors": declared,
                "roles": list(ROLES), "original_sha256": original_hash,
                "companion_sha256": sha256(canonical(candidate)).hexdigest(),
            }
            hashed.update(canonical(row) + b"\n")
            records[original_hash] = row | {"original_case": original, "companion_case": candidate}
    if len(records) != 4800 or hashed.hexdigest() != PRODUCER_REGISTRY_SHA256:
        raise ValueError("producer MUSCL registry does not match the frozen source census")
    return records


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


def round_binary64(value):
    """Round rationals in the finite, normal range of the frozen cases."""
    if not value:
        return Fraction(0)
    magnitude = abs(Fraction(value))
    exponent = magnitude.numerator.bit_length() - magnitude.denominator.bit_length()
    if magnitude < Fraction(2)**exponent:
        exponent -= 1
    assert -1022 <= exponent < 1023, "companion word outside the frozen oracle range"
    spacing = Fraction(2)**(exponent - 52)
    units = magnitude / spacing
    lower, rem = divmod(units.numerator, units.denominator)
    if 2*rem > units.denominator or (2*rem == units.denominator and lower % 2):
        lower += 1
    return (-1 if value < 0 else 1) * lower * spacing


def companion_density(x, round_word):
    return round_word(1 + round_word(round_word(x + round_word(x*x))/16))


def companion_initial_state(x, speed, round_word):
    density = companion_density(x, round_word)
    momentum = round_word(density*speed)
    energy = round_word(2 + round_word(round_word(momentum*speed)/2))
    return density, momentum, Fraction(0), energy


def identity(value):
    return value


def geometric_companion_centres(case):
    mesh = case["mesh"]
    assert mesh["left"] == 0 and mesh["right"] == 1 and mesh["cells"] == 8
    assert mesh["grading"] == {"kind": "geometric", "ratio": 9/8}
    cumulative = [Fraction(0)]
    power = Fraction(1)
    for _ in range(mesh["cells"]):
        cumulative.append(round_binary64(cumulative[-1]+power))
        power = round_binary64(power*Fraction(9,8))
    nodes = [round_binary64(x/cumulative[-1]) for x in cumulative[:-1]] + [Fraction(1)]
    widths = [round_binary64(right-left) for left,right in zip(nodes,nodes[1:])]
    total = sum(widths)
    edges = [length/total for length in accumulate(widths, initial=0)]
    return tuple(round_binary64((left+right)/2) for left,right in zip(edges,edges[1:]))


def check_companion_fields(case, stage, *, round_word=identity):
    speed = Fraction(case["initial_condition"]["fields"]["vx"])
    time = Fraction(decoded(stage["time_word"]))

    def check_fields(point, samples):
        x = Fraction(decoded(point[0]))
        y = round_word(x - round_word(speed*time))
        expected = {"rho": companion_density(y, round_word), "p": 1, "vx": speed, "vy": 0}
        for sample in samples:
            field = expected[sample["field"]]
            if round_word is round_binary64:
                assert sample["word"] == word(float(field)), "companion exterior field"
            else:
                assert Fraction(decoded(sample["word"])) == field, "companion exterior field"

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


def check_initial_state(role, case, run, *, producer=None):
    speed = Fraction(case["initial_condition"]["fields"]["vx"])
    rounded = role == "companion" and producer == "geometric-graded"
    if rounded:
        expected_centres = geometric_companion_centres(case)
        assert [centre[0] for centre in run["mesh"]["centres"]] == [word(float(x)) for x in expected_centres], (
            "paired producer centre")
    for centre, words in zip(run["mesh"]["centres"], run["initial_words"], strict=True):
        x = Fraction(decoded(centre[0]))
        if role == "original":
            rho = Fraction(9,8) if Fraction(3,8) <= x < Fraction(5,8) else Fraction(1)
            expected = (rho, rho*speed, 0, 2+rho*speed*speed/2)
        else:
            expected = companion_initial_state(x, speed, round_binary64 if rounded else identity)
        if rounded:
            assert list(words) == [word(float(value)) for value in expected], "paired initial state"
        assert tuple(Fraction(decoded(bits)) for bits in words) == expected, "paired initial state"


def check_effective_activity(stage, trace, expected):
    assert has_muscl_slope(stage), "companion has no effective slope"
    assert {key.split(".")[3] for key in expected} <= high_transfer_branches(trace), (
        "a required branch has no high-order visit")


def check_activity(role, case, trace, expected, *, producer=None):
    from f9_batch_cases import check_grading
    from check_f9_blend_grading import grading as producer_grading

    assert role in ROLES and eligible(case)
    run = trace["run"]
    step, = run["steps"]
    stage, = step["stages"]
    check_fe_clock(case, run, step, stage)
    assert stage["input_words"] == run["initial_words"] and stage["output_words"] == run["final_words"]
    grading = case["mesh"].get("grading", {"kind": "uniform"})
    if producer is None:
        assert grading["kind"] in {"uniform", "widths"}
        geometry = "widths-graded" if grading["kind"] == "widths" else "uniform"
    else:
        geometry = producer
        assert grading == producer_grading(producer), "paired producer grading"
    check_grading(case, run, geometry)
    rounded = role == "companion" and producer == "geometric-graded"
    round_word = round_binary64 if rounded else identity
    speed = Fraction(case["initial_condition"]["fields"]["vx"])
    assert abs(speed * Fraction(decoded(step["dt_word"]))) <= Fraction(1, 512)
    check_initial_state(role, case, run, producer=producer)
    if role == "original":
        assert case["initial_condition"]["fields"]["rho"] == PLATEAU
        blend = stage["reconstruction_blend"]
        assert blend["interior"] and blend["boundary"]
        assert all(face["applied_transfer_words"] == face["low"]["transfer_words"]
                   for group in ("interior", "boundary") for face in blend[group]), "historical plateau transfer"
    else:
        assert case["initial_condition"]["fields"]["rho"] == "1+(x+x*x)/16"
        check_companion_fields(case, stage, round_word=round_word)
        check_effective_activity(stage, trace, expected)


def reject_inactive_companion(case, trace, expected, *, producer=None):
    altered = deepcopy(trace)
    blend = altered["run"]["steps"][0]["stages"][0]["reconstruction_blend"]
    for field in ("interior", "boundary"):
        for face in blend[field]:
            face["applied_transfer_words"] = face["low"]["transfer_words"]
    try:
        check_activity("companion", case, altered, expected, producer=producer)
    except AssertionError as error:
        assert str(error) == "a required branch has no high-order visit"
    else:
        raise AssertionError("positive factors with inactive transfers were credited")


def check_pair_mutations(binary, target, case_path, output, native, full, expected, *, producer=None):
    """Distinguish assigned case identity, exterior samples and actual activity."""
    from check_f9_installed import invoke
    from check_f9_reconstruction_blend import require_mutation_refusal
    from f9_affine_campaign import SCHEDULES

    fixed = ("euler.bounded-1d-graded.segment.far-field.rusanov.muscl.minmod."
             "blend-reconstruction.legacy.fe.fixed-dt.")
    inspect_exterior = any(key.startswith(fixed) for key in expected)
    if not inspect_exterior and producer is None:
        return set()
    case = json.loads(case_path.read_bytes())
    reject_inactive_companion(case, full, expected, producer=producer)
    if not inspect_exterior:
        return {"paired-inactive-transfer"}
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
        check_activity("companion", case, altered, expected, producer=producer)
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

    return {"paired-clock-mismatch", "paired-exterior-word", "paired-inactive-transfer"}
