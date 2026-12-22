"""Validate the individual native roles of a frozen F9 refusal witness pair."""

from fractions import Fraction
from functools import cache
from hashlib import sha256
import json

from check_f8_installed import word
from check_f9_installed import canonical, close, decoded, digest_path, invoke


ROLES = ("negative", "positive")
REGISTRY = "specifications/fixtures/f09/nominal-refusal-witnesses.jsonl"
REGISTRY_SHA256 = "72a93e98c76ddc6889a8dfe69586273dbaeeae780ad7dc407611d25fbcd50c72"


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
    for row in rows:
        case = row["positive_case"]
        profile = case["evidence"]["kind"]
        if (row["original_exit_code"] != 2 or row["expected_status"]["status"] != "refused"
                or row["expected_status"]["guarantee"] is not False
                or row["expected_status"]["reason"] != row["reason"]
                or row["expected_status"]["kind"] != profile
                or {key.rsplit(".", 1)[1] for key in row["keys"]} != {profile}
                or sha256(canonical(case)).hexdigest() != row["positive_sha256"]):
            raise ValueError("nominal refusal witness identities disagree")
    return records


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
            "executable_sha256": expected["executable_sha256"], "negative_status_sha256": digest_path(envelope)}


def density(recipe, x, y, t, *, exterior):
    if recipe == "line-far-field-quartic":
        z = x - t/4
        return 1 + (z + z**2 + z**4)/32
    if recipe == "supersonic-line-protected-inflow":
        return Fraction(1) if exterior else 1 + max(x - Fraction(11, 16), 0)/4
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


def check_positive_data(row, case, run):
    recipe = row["recipe"]
    dimension = case["schema_version"]
    vx = Fraction(2) if any("supersonic-inflow" in key for key in row["keys"]) else Fraction(1, 4)
    if dimension == 2:
        expected = []
        for cell in case["mesh"]["cells"]:
            x, y = (sum(Fraction(vertex[axis]) for vertex in cell["vertices"])/4 for axis in (0, 1))
            rho = density(recipe, x, y, 0, exterior=False)
            expected.append([word(float(value)) for value in (rho, rho*vx, 0, 2 + rho*vx**2/2)])
        assert run["initial_words"] == expected, "initial indexed refusal witness data"
    else:
        faces = [Fraction(decoded(value)) for value in run["mesh"]["line_faces"]]
        for lo, hi, words in zip(faces[:-1], faces[1:], run["initial_words"], strict=True):
            rho = density(recipe, (lo+hi)/2, 0, 0, exterior=False)
            for value, expected in zip(words, (rho, rho*vx, 0, 2 + rho*vx**2/2), strict=True):
                close(decoded(value), float(expected), "initial line refusal witness datum")

    sampled = 0
    for step in run["steps"]:
        for stage in step["stages"]:
            if stage["kind"] != "forward":
                continue
            t = Fraction(decoded(stage["time_word"]))
            for face in stage["boundary"]:
                for node in face["nodes"]:
                    x, y = (Fraction(decoded(value)) for value in node["point_words"])
                    for sample in node["realized"]["samples"]:
                        kind = sample["field"]
                        if kind == "rho":
                            expected = density(recipe, x, y, t, exterior=True)
                            sampled += 1
                        else:
                            expected = {"p": 1, "vx": vx, "vy": 0}[kind]
                        close(decoded(sample["word"]), float(expected), "prescribed refusal witness field")
    assert sampled > 0, "positive refusal witness did not read prescribed density"
