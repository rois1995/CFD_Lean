"""Validate the individual native roles of a frozen F9 refusal witness pair."""

from copy import deepcopy
from fractions import Fraction
from functools import cache
from hashlib import sha256
import json

from check_f8_installed import word
from check_f9_installed import canonical, close, decoded, digest_path, invoke


ROLES = ("negative", "positive")
REGISTRY = "specifications/fixtures/f09/nominal-refusal-witnesses.jsonl"
REGISTRY_SHA256 = "72a93e98c76ddc6889a8dfe69586273dbaeeae780ad7dc407611d25fbcd50c72"
SHARD25_REGISTRY = "specifications/fixtures/f09/shard25-refusal-witnesses.jsonl"
SHARD25_REGISTRY_SHA256 = "47d211cf63bf14c95a54e754ea389485e5d0d51242a51e3aed244ebafef5470c"
REPLACEMENT_REGISTRY = "specifications/fixtures/f09/shard25-open-ten-witnesses.jsonl"
REPLACEMENT_REGISTRY_SHA256 = "962f540b8abd2755f3669274d5733ab33836889d59cd82182042446e7848b1d1"
TRANSFER_REGISTRY = "specifications/fixtures/f09/shard25-transfer-rounding-witnesses.jsonl"
TRANSFER_REGISTRY_SHA256 = "17cdbc009da6ddeae30da1e66e5f785f2a8ac21e43d370ba13dd9a1d5672b5c6"
TRANSFER_ROUNDING = "transfer_rounding_individually_proved"
EPO_MEAN_DIAGNOSES = {
    12889: "9b64261a1e307e089f9643096bdeba5bccd75fca83ed19a9d9c7c20567fea74d",
    15193: "9265819bb3e54a1ecc48e11408c5e2374d0a5dc06dbaad12ede3ac4fbd2df6df",
    17497: "3712516adc41df5f0f4dc5e4fa35993a58705b2291387c0d00dd0da81845d5f0",
    19801: "762c3ba6066b11c15ae6d75a20f21bad70e6214a55098032be01e1b80a532ba6",
    22105: "194a7b82d73b5f4f47c2a7e1627d1f137d1d5fcb228a751834426cd9abbdd538",
}
EPO_MEAN_SOURCE = {
    "Driver.lean": "fb9cae3962756e9b0ec8bf2aecb0f3ace3e4749401919a2e62dc50b836e8f91a",
    "PhysicalRun.lean": "f496999ca93ff9f813b1a5ec2500a35dacdf3fa9ea1477389ea0bb795d88a2ab",
    "EpoStage.lean": "5514be82d87e48de7fd6d30ea839cc5c114c51b5a2167ad6d4157943d70a461f",
    "EpoOccurrences.lean": "1d698b877273872c949e5ffd32e3e37e3ea2d643bbdb9c84e1fb650d2196b71a",
    "NativeRadial.lean": "238e254d226cc5bb966b88faee634d92d9e4c9bdd7304ed6a20cb67a8d2f416a",
    "NativeWeakBudget.lean": "6ba00fd66f09765c6e0ac12941214cdfd4fcefe93adf106687cccc4483ffec3f",
}
EPO_MEAN_A15_SOURCE = EPO_MEAN_SOURCE | {
    "Driver.lean": "ea45933766b3fde146f602a6e5e28ad5cb9eefc8076cfb8cb5652683a3247d8a",
    "EpoOccurrences.lean": "2b33626c286463c8823b84c3ef3f38c2e9ddd811a5ea4d6fdf3b58801e8787e5",
    "EpoStage.lean": "c6463c8f8940ae7af83ede647e35fa38a3d38bcbb230fed8c8963ee10e533956",
}


EPO_MEAN_A18_SOURCE = EPO_MEAN_A15_SOURCE | {
    "Driver.lean": "66d13c3f38928f685fd3a28b826fe29550bc3c682c890546a83317b56a574baf",
    "PhysicalRun.lean": "2a732d15ce2149d74cb8b18261f763e4c90bb92bc596a9ec38c3ea461f672975",
    "EpoStage.lean": "8104792f54629cbc8b746cb37d95d0f398d945bb09d905370529fe2342602f4d",
    "NativeRadial.lean": "218be07a089daa95d363dfa58e75e11e52eadb7f86244abfda9e37f95c9ff61d",
    "NativeWeakBudget.lean": "f607d695753b24455d46ba15197546d8f5d94d0bf8a251dd7420c7ead950e32e",
}


EPO_MEAN_A19_SOURCE = EPO_MEAN_A18_SOURCE | {
    "Driver.lean": "c913d87d8840b7a14a7e9fd48ecd1b58fd1ab3fb750bb1a30451f969018a2413",
    "PhysicalRun.lean": "627d8a697f2077153741ef87a09e6f60806bcc768d123c75632b642fa4102b0e",
    "NativeRadial.lean": "45f75c75884c8f3a128124188e77f85ff9eaf343340c76dd9ca077bc03f19551",
    "NativeWeakBudget.lean": "48b4117780dbf6c17b1ac86003574bcafe9d7bbc3f743b46738e10238f435ac0",
}


@cache
def registry(root):
    data = (root / REGISTRY).read_bytes()
    if sha256(data).hexdigest() != REGISTRY_SHA256:
        raise ValueError("nominal refusal witness registry differs from its frozen digest")
    rows = [json.loads(line) for line in data.splitlines()]
    records = {row["original_sha256"]: row for row in rows}
    keys = [key for row in rows for key in row["keys"]]
    case_digests = [row[field] for row in rows for field in ("original_sha256", "positive_sha256")]
    if len(records) != 20 or len(keys) != 33 or len(set(keys)) != len(keys) or len(set(case_digests)) != 40:
        raise ValueError("nominal refusal witness registry has missing or repeated roles")
    shard25 = (root / SHARD25_REGISTRY).read_bytes()
    if sha256(shard25).hexdigest() != SHARD25_REGISTRY_SHA256:
        raise ValueError("shard-25 refusal witness registry differs from its frozen digest")
    scoped = sorted(map(json.loads, shard25.splitlines()), key=lambda row: row["archive_index"])
    reasons = {"last_update_rounding_individually_proved": "entropy-budget-exceeded",
               "strict_pair_sign_individually_proved": "positive-entropy-defect"}
    required = set()
    if (len(scoped) != 42 or len({row["archive_index"] for row in scoped}) != 42
            or sum(len(row["keys"]) for row in scoped) != 78):
        raise ValueError("shard-25 refusal witness registry omitted or repeated visits")
    for row in scoped:
        declared = set(row["keys"])
        duplicate = declared & required
        if (row["archive_index"] % 32 != 25 or declared.intersection(keys)
                or row["positive_case"]["evidence"]["kind"] != "f9-stage-v1"
                or not declared - required or len(declared) != len(row["keys"])
                or row["credited_keys"] != sorted(declared - required)
                or any(key.split(".")[3] != "symmetry" for key in duplicate)):
            raise ValueError("shard-25 refusal visit or selector ownership mismatch")
        required.update(declared)
        row["reason"] = reasons[row["cause"]]
    if len(required) != 71:
        raise ValueError("shard-25 refusal witness registry omitted selector keys")
    apply_replacements(root, scoped)
    combined = rows + scoped + transfer_rounding_rows(root, required | set(keys))
    case_digests = [row[field] for row in combined for field in ("original_sha256", "positive_sha256")]
    if len(set(case_digests)) != len(case_digests):
        raise ValueError("shard-25 refusal witness registry repeated a datum")
    for row in combined:
        case = row["positive_case"]
        profile = case["evidence"]["kind"]
        if (row["original_exit_code"] != 2 or row["expected_status"]["status"] != "refused"
                or row["expected_status"]["guarantee"] is not False
                or row["expected_status"]["reason"] != row["reason"]
                or row["expected_status"]["kind"] != profile
                or {key.rsplit(".", 1)[1] for key in row["keys"]} != {profile}
                or sha256(canonical(case)).hexdigest() != row["positive_sha256"]):
            raise ValueError("nominal refusal witness identities disagree")
    return {row["original_sha256"]: row for row in combined}


def transfer_rounding_rows(root, occupied):
    data = (root / TRANSFER_REGISTRY).read_bytes()
    if sha256(data).hexdigest() != TRANSFER_REGISTRY_SHA256:
        raise ValueError("transfer-rounding registry differs from its frozen digest")
    rows = list(map(json.loads, data.splitlines()))
    keys = [key for row in rows for key in row["selectors"]]
    if ([row["ordinal"] for row in rows] != [13625, 20505, 20537]
            or len(keys) != 5 or len(set(keys)) != 5 or occupied.intersection(keys)):
        raise ValueError("transfer-rounding witness selector ownership mismatch")
    for row in rows:
        original = row["original_case"]
        expected = deepcopy(original)
        expected["initial_condition"]["fields"]["rho"] = "1+x/32"
        for patch in expected["boundary_condition"]["patches"]:
            if patch["name"] == "west" or patch["kind"] == "far-field":
                patch["fields"]["rho"] = "1+(x-t/4)/32"
        if (row["positive_case"] != expected
                or sha256(canonical(original)).hexdigest() != row["original_sha256"]):
            raise ValueError("transfer-rounding witness changed its original or prescribed data")
        row.update(archive_index=row["ordinal"], keys=row["selectors"],
                   credited_keys=row["selectors"], cause=TRANSFER_ROUNDING,
                   reason="entropy-budget-exceeded")
    return rows


def apply_replacements(root, scoped):
    data = (root / REPLACEMENT_REGISTRY).read_bytes()
    if sha256(data).hexdigest() != REPLACEMENT_REGISTRY_SHA256:
        raise ValueError("shard-25 replacement registry differs from its frozen digest")
    replacements = list(map(json.loads, data.splitlines()))
    if len(replacements) != 10 or len({new["index"] for new in replacements}) != 10:
        raise ValueError("shard-25 replacement registry omitted or repeated a group")
    if {new["index"] for new in replacements if new["proof"] is not None} != EPO_MEAN_DIAGNOSES.keys():
        raise ValueError("replacement registry altered the original EPO mean assignments")
    verify_epo_mean_source(root)
    originals = {row["archive_index"]: row for row in scoped}
    for new in replacements:
        index = new["index"]
        row = originals[index]
        if (row["positive_sha256"] != new["previous_positive_sha256"]
                or any(row[field] != new[field] for field in ("original_sha256", "keys", "credited_keys"))):
            raise ValueError("replacement changed its original case or branch ownership")
        proof = new["proof"]
        if proof is not None:
            expected = {"external": False, "fe_label": 0, "guarantee": False, "incidence": 1,
                        "kind": "f9-stage-v1", "reason": "entropy-budget-exceeded",
                        "schema_version": 1, "status": "refused", "step": 0}
            if (proof["negative_control"] != "mean-over-budget"
                    or new["positive_case"]["scheme"]["correction"] != "epo"
                    or row["expected_status"] != expected):
                raise ValueError("EPO mean guard cannot be bound to the original refusal")
            row["mean_budget_diagnosis_sha256"] = EPO_MEAN_DIAGNOSES[index]
        row["superseded_positive_sha256"] = row["positive_sha256"]
        row.update({field: new[field] for field in ("positive_case", "positive_sha256", "recipe")})


def verify_epo_mean_source(root):
    # The refusal tuple reports a reason, not the guard that produced it.
    directory = root / "CFDLean/Exec/FV/Contracts/EulerHO"
    observed = {path: digest_path(directory / path) for path in EPO_MEAN_SOURCE}
    if observed not in (EPO_MEAN_SOURCE, EPO_MEAN_A15_SOURCE, EPO_MEAN_A18_SOURCE, EPO_MEAN_A19_SOURCE):
        raise ValueError("the original EPO mean diagnosis requires a new guard-path check")


def role_binding(row, role):
    if role == "negative" and "mean_budget_diagnosis_sha256" in row:
        return {"mean_budget_diagnosis_sha256": row["mean_budget_diagnosis_sha256"]}
    if role == "positive" and "superseded_positive_sha256" in row:
        return {"replacement_case_sha256": row["positive_sha256"]}
    return {}


def expected_negative(row, binary_sha256):
    return {"case_sha256": row["original_sha256"], "executable_sha256": binary_sha256,
            "exit_code": row["original_exit_code"], "native": row["expected_status"]}


def capture_negative(install, target, case, row, keys):
    binary = install / "bin" / f"fv{case['schema_version']}d"
    path, run = target / "case.json", target / "run"
    path.write_bytes(canonical(case))
    expected = expected_negative(row, digest_path(binary))
    if digest_path(path) != expected["case_sha256"]:
        raise ValueError("wrong original nominal refusal case")
    exit_code, status = invoke(binary, target, path, "--output", run,
                               status=expected["exit_code"], return_exit=True)
    observed = expected | {"exit_code": exit_code, "native": status}
    if observed != expected or (run / "f9-trace.json").exists():
        raise ValueError("original nominal input did not reproduce its frozen refusal")
    envelope = target / "negative-status.json"
    envelope.write_bytes(canonical(observed))
    return {"selectors": list(keys), "case_sha256": expected["case_sha256"],
            "executable_sha256": expected["executable_sha256"],
            "negative_status_sha256": digest_path(envelope)} | role_binding(row, "negative")


def density(recipe, x, y, t, *, exterior, inflow_edge=Fraction(11, 16)):
    if recipe == "advected-affine-inflow":
        return 1 + (x - 2*t)/32
    if recipe == "advected-affine-subsonic-contact":
        return 1 + (x - t/4)/32
    if recipe == "compressive-superbee-interior":
        return Fraction(1)
    if recipe == "line-far-field-quartic":
        z = x - t/4
        return 1 + (z + z**2 + z**4)/32
    if recipe == "supersonic-line-protected-inflow":
        return Fraction(1) if exterior else 1 + max(x - inflow_edge, 0)/4
    if recipe == "plane-far-field-quartic":
        z = x - t/4
        return 1 + (z + y)/16 + (z**4 + y**4)/32
    row = min(7, max(0, int(8*y)))
    if recipe == "plane-open-transverse-separated-mc":
        return 1 + Fraction((0, 8, 2, 5, 10, 3, 9, 1)[row], 64)
    if recipe != "plane-open-transverse-quartic":
        raise ValueError("unknown nominal refusal witness data")
    z = Fraction(2*row+1, 16) if exterior else y
    return 1 + (z + z**2 + z**4)/16


def check_epo_cell_factor(run):
    first = run["steps"][0]["stages"][0]
    assert first["kind"] == "forward" and first["label"] == 0
    cell, = (row for row in first["epo_factors"] if row["cell"] == 3)
    factor = Fraction(cell["factor"])
    assert 0 < factor < 1, "cell-3 EPO radial factor is not strictly between zero and one"
    return factor


def check_positive_data(row, case, run):
    recipe = row["recipe"]
    dimension = case["schema_version"]
    compression = recipe == "compressive-superbee-interior"
    wall = recipe == "quartic_line_original_wall" or (
        compression and any(".slip-wall-" in key for key in row["keys"]))
    supersonic = any("supersonic-inflow" in key for key in row["keys"])
    vx = Fraction(2) if supersonic else Fraction(1, 4)
    if wall:
        vx = Fraction(0)
    original_recipe = {
        "quartic_line_original_wall": "line-far-field-quartic",
        "quartic_line_original_open_law": "line-far-field-quartic",
        "protected_six_cell_inflow": "supersonic-line-protected-inflow",
        "bivariate_quartic_original_far_field": "plane-far-field-quartic",
        "transverse_quartic_original_open_law": "plane-open-transverse-quartic",
    }.get(recipe, recipe)
    inflow_edge = Fraction(11, 16)
    if recipe == "protected_six_cell_inflow":
        widths = case["mesh"].get("grading", {}).get("values")
        inflow_edge = sum(map(Fraction, widths[:6])) if widths is not None else Fraction(6, case["mesh"]["cells"])

    def rho_at(x, y, t, *, exterior):
        return density(original_recipe, x, y, t, exterior=exterior, inflow_edge=inflow_edge)

    if dimension == 2:
        expected = []
        for cell in case["mesh"]["cells"]:
            x, y = (sum(Fraction(vertex[axis]) for vertex in cell["vertices"])/4 for axis in (0, 1))
            rho = rho_at(x, y, 0, exterior=False)
            expected.append([word(float(value)) for value in (rho, rho*vx, 0, 2 + rho*vx**2/2)])
        assert run["initial_words"] == expected, "initial indexed refusal witness data"
    else:
        faces = [Fraction(decoded(value)) for value in run["mesh"]["line_faces"]]
        for i, (lo, hi, words) in enumerate(zip(faces[:-1], faces[1:], run["initial_words"], strict=True)):
            rho = rho_at((lo+hi)/2, 0, 0, exterior=False)
            if compression:
                v = vx + {2: Fraction(1, 4), 4: Fraction(-1, 4)}.get(i, 0)
                pressure = Fraction(1, 512) if 2 <= i <= 4 else Fraction(1)
                assert words == [word(float(q)) for q in (rho, rho*v, 0, 2*pressure+rho*v**2/2)], (
                    "compressive EPO witness initial words", i)
                continue
            for value, expected in zip(words, (rho, rho*vx, 0, 2 + rho*vx**2/2), strict=True):
                close(decoded(value), float(expected), "initial line refusal witness datum")
    if compression:
        check_epo_cell_factor(run)

    sampled = 0
    for step in run["steps"]:
        for stage in step["stages"]:
            if stage["kind"] != "forward":
                continue
            t = Fraction(decoded(stage["time_word"]))
            for face in stage["boundary"]:
                for node in face["nodes"]:
                    x, y = (Fraction(decoded(value)) for value in node["point_words"])
                    if wall:
                        assert not node["realized"]["samples"], "wall witness read prescribed data"
                    for sample in node["realized"]["samples"]:
                        kind = sample["field"]
                        if kind == "rho":
                            expected = rho_at(x, y, t, exterior=True)
                            sampled += 1
                        else:
                            expected = {"p": 1, "vx": vx, "vy": 0}[kind]
                        close(decoded(sample["word"]), float(expected), "prescribed refusal witness field")
    if not wall:
        assert sampled > 0, "positive refusal witness did not read prescribed density"
