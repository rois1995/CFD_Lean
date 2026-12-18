"""Assemble and describe a scoped native CFD_Lean release bundle."""

import argparse
from datetime import datetime, timezone
from fractions import Fraction
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import struct
import subprocess
import sys
import tarfile
import tempfile


TARGET = "linux-x86_64-sse2-le"
TOOLCHAIN = "leanprover/lean4:v4.36.0"
FLAGS = ["-ffp-contract=off", "-fno-fast-math"]
FP3 = "burgers-first-order-ssprk3"
MUSCL = "burgers-muscl-vanleer-ssprk3"
WENO = "burgers-weno-js5-ssprk3"
FP3_PIN = "4db9bb6f594b1ecadd8029caeb97aa899fb1ecd2"
HO64_PIN = "3a158d7aef02de509cb762477904779f3478dac2"
MD64_PIN = "fb5e1e8ea757961088ba41cd2c398cd7631ff05a"
FP3_THEOREM = "CFDLeanFP.BurgersFE.ssprk3_manifest_sound"
HO64_THEOREMS = {
    MUSCL: "CFDLean.Exec.FV.Contracts.HighOrderBinary64.muscl_record_sound",
    WENO: "CFDLean.Exec.FV.Contracts.HighOrderBinary64.weno_record_sound",
}
MD64_ROUTES = {
    "cartesian-burgers": ("fv2d", "md64BurgersReplay", "Burgers", 4),
    "euler-line": ("fv1d", "md64EulerLineReplay", "EulerLine", 4),
    "euler-cartesian": ("fv2d", "md64EulerCartesianReplay", "EulerCartesian", 7),
}
RECONSTRUCTIONS = ("first-order", "muscl", "weno-js5")
BINARIES = {
    f"bin/{name}" for name in ("fv1d", "fv2d", *(route[1] for route in MD64_ROUTES.values()))
}
F6_BINARIES = BINARIES | {"bin/cfdlean-f6-replay"}
F6_SHARE = "share/cfdlean/f6"
F6_MATRIX = f"{F6_SHARE}/acceptance-matrix.json"
F6_MATRIX_SHA256 = "0d65c8d59b1aac6d9378aa5b6c763b51123044b14ea80e845c006a07c6588306"
F6_CASES_SHA256 = "2e8c4f2f370c8c5fa1fba578c30420ec4381032b2947025e31898e2e4952bb93"
F6_REVISION = "91914556d35160c36ab9fbd81b98fec8cec5ba56"
F6_REVIEW = (F6_REVISION, "a0fb5bfdb14e8624b0f8e95b1398c7f01a9b25e473a7339716129acbf664d85c")
F6_CHECKERS = {
    ("fv1d", "burgers"): "certifyBurgersLineSegments_sound",
    ("fv1d", "euler"): "certifyEulerLineSegments_sound",
    ("fv2d", "burgers"): "certifyBurgersCartesianSegments_sound",
    ("fv2d", "euler"): "certifyEulerCartesianSegments_sound",
}
EULER_SCOPES = {
    "f7": ("certificate", "CFDLean.Exec.FV.Contracts.EulerFace.verifyRun_sound",
           "cd62576ff331e0915db8c6bc22b5b219ba505596741bdb8f40ea95d33e5656b5",
           "08f731818d55730aa9dff28c671b58636f1d46f3594b679d2e1187f7e352baee"),
    "f8": ("certified", "F8Driver.verifyBoundaryRun_sound",
           "ca52ecd1957fd0072a6ea81d79baae822b1bed98ccfd3a1b0c5de2d9c0b0a102",
           "ee97c2daf0d90a82e9247982c8b5948ea200672958dcb3a055777f3850ed4eb8"),
}

EULER_REVIEWS = {
    "f7": ("e46bfb6d7b3bcc340eaa96f27f84b9fe871f8e76", "848df82a6d45fcc9087effd757c2d63a2cafc143e0db10b33e9a6b5e24cf15f8"),
    "f8": ("710824e6eb052f691ba274d0ac0df3f9c25d10d9", "8998f8b6b833cd370ad2c818a8db3dbf559b630a5a20ce13bd515e9eb05aef39"),
}

EULER_PROOF = {
    "f7": ("f7-euler-face-policies.md", "FACE", "FV-EULER-FACE-Freeze.md",
           "cbe201c981e10fec02b13ce120889faeb74fe1f0aeecb1035c9533cabb5aef1e",
           "d56446f983e5d35e7954f993c51b569acbaa35c25b73d564325ca6bdbd5c524b"),
    "f8": ("f8-euler-boundaries.md", "BOUNDARY", "FV-EULER-BOUNDARY-Freeze.md",
           "72c196aa05052fa7eaa72e60759d9b1c4c89975660550594c509d20982325cb4",
           "82cab8b89aef4cb2f307fd73b5fce90b16c14ebe37e4196e1160a3c2a9b6c5c1"),
}

RELEASE_REVIEWS = {
    "composition": ("4f9b0391bd5a4ec30bbd7c8da9cc2fbe4c0dbcf2", "d599a513733d200918081c2cc747b35c2b87ea84e7efe294ee1df1efa0bdcf67"),
    "fp3": ("0e72aed15663f3a4b610f1ebb31bd58fca9519f7", "d88dc350985d9f1f2fdd46f95dca9faa6de95961703a722ee47dc2074989ec6e"),
    "ho64": ("9f08413bcd3faacb3af084928dce880b52fe0246", "5afe69bc5a394d26642b8b996df977fd5ee3e82b524c92eb30a2d13c75043beb"),
    "c5": ("27853e05f88e10d7923347bf1bc2a7f7ad9e5ec9", "d3c0a5f124ca2f1ec3dbceb59fad4909b366624286423a200b96b31b6447b71a"),
    "md64": (MD64_PIN, "b57baae97fb7a53044e9d29f0a1c0507513f11d75a545b4282c5615858ac4e29"),
}


class QualificationError(ValueError):
    """The input does not establish a qualified package."""


def require(condition, reason):
    if not condition:
        raise QualificationError(reason)


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def is_hex(value, size):
    return isinstance(value, str) and re.fullmatch(f"[a-f0-9]{{{size}}}", value) is not None


def unique_keys(items):
    result = {}
    for key, value in items:
        require(key not in result, f"duplicate JSON key {key}")
        result[key] = value
    return result


def decode_json(data):
    def invalid_number(token):
        raise QualificationError(f"invalid JSON number {token}")

    return json.loads(data, object_pairs_hook=unique_keys, parse_constant=invalid_number)


def read_json(path):
    return decode_json(path.read_bytes())


def canonical_json(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()


def utc_time(value):
    require(isinstance(value, str) and re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z", value),
            "expected UTC time in YYYY-MM-DDTHH:MM:SSZ form")
    return datetime.fromisoformat(value).astimezone(timezone.utc)


def safe_member(name):
    if not isinstance(name, str) or re.fullmatch(r"[a-zA-Z0-9_][a-zA-Z0-9_./-]*", name) is None:
        return False
    path = PurePosixPath(name)
    return path.as_posix() == name and not path.is_absolute() and ".." not in path.parts


def record_paths(method, executable_hash):
    require(is_hex(executable_hash, 64), "invalid executable digest")
    if method == FP3:
        filename = f"fp3-qualified/{executable_hash}.json"
    else:
        require(method in HO64_THEOREMS, "unknown runtime record method")
        filename = f"ho-binary64-qualified/{method}/{executable_hash}.json"
    return f"records/{filename}", f"usr/share/cfdlean/{filename}"


def runtime_record_valid(record, name, executable_hash):
    if not isinstance(record, dict):
        return False
    method = "ssprk3" if name == FP3 else name
    pin = FP3_PIN if name == FP3 else HO64_PIN
    theorem = FP3_THEOREM if name == FP3 else HO64_THEOREMS[name]
    return (type(record.get("schema_version")) is int and record["schema_version"] == 1
            and record.get("executable_sha256") == executable_hash
            and record.get("method") == method and record.get("checker_theorem") == theorem
            and record.get("scientific_revision") == pin and record.get("target") == TARGET
            and record.get("lean_toolchain") == TOOLCHAIN and record.get("compiler_flags") == FLAGS
            and is_hex(record.get("compiler_sha256"), 64) and is_hex(record.get("runtime_sha256"), 64)
            and len(record) == 10)


def required_context_files(stage):
    paths = {
        "metadata/source.json", "metadata/environment.json", "metadata/dynamic-dependencies.txt",
        "metadata/runtime-environment.json", "metadata/lean-toolchain", "metadata/lake-manifest.json",
        "logs/build.log", "logs/compiler-commands.txt", "logs/linker-command.txt",
        "logs/fv1d-linker-arguments.rsp", "logs/disassembly.txt",
        "proof/evidence/SHA256SUMS", "proof/evidence/verification.json",
        "proof/evidence/raw-types.json", "proof/evidence/kernel-inventory.log",
        "proof/catalog/theorems.json", "proof/catalog/capabilities.json",
        "proof/reviews/CONTRACTS/FP3-RUN-Acceptance.md",
        "proof/reviews/CONTRACTS/HO-BINARY64-Acceptance.md",
        "proof/reviews/CONTRACTS/C5-Entropy-Acceptance.md",
        "proof/reviews/CONTRACTS/COMPOSABILITY-Acceptance.md",
        "proof/specifications/CONTRACTS-FV-MULTIDIMENSIONAL-results.json",
        "replay/fp3/replay.json", "replay/fp3/arithmetic-controls.json",
        "replay/ho64/replay.json",
    }
    if stage == "tagged":
        paths.update({"proof/reviews/CONTRACTS/FV-Multidimensional-Acceptance.md",
                      "proof/reviews/CONTRACTS/FV-Qualified-Release-Acceptance.md"})
    for route in MD64_ROUTES:
        controls = "zero-epsilon.json" if route == "cartesian-burgers" else "controls.json"
        for report in ("report.json", controls):
            paths.add(f"replay/md64/{route}/{report}")
        for scheme in RECONSTRUCTIONS:
            for filename in ("case.json", "native.json", "checked.json"):
                paths.add(f"replay/md64/{route}/{scheme}/{filename}")
    return paths


def validate_source(source):
    require(isinstance(source, dict) and set(source) == {"commit", "tree", "version", "stage", "tag", "tag_object"},
            "unexpected source metadata fields")
    require(is_hex(source["commit"], 40) and is_hex(source["tree"], 40), "invalid source identity")
    require(isinstance(source["version"], str) and re.fullmatch(r"v[0-9]+\.[0-9]+\.[0-9]+", source["version"]),
            "invalid release version")
    if source["stage"] == "tagged":
        require(source["tag"] == source["version"] and is_hex(source["tag_object"], 40), "missing annotated tag identity")
    else:
        require(source["stage"] == "draft" and source["tag"] is None and source["tag_object"] is None,
                "invalid draft identity")
    return source


def source_metadata(payload):
    return validate_source(read_json(payload / "metadata/source.json"))


def runtime_binding(payload, name, files, replay, expected_record_hash, expected_record=None):
    executable_hash = files["bin/fv1d"]["sha256"]
    record, install = record_paths(name, executable_hash)
    require(record in files and files[record]["size"] <= 65536, f"{name}: missing or oversized runtime record")
    value = read_json(payload / record)
    require(runtime_record_valid(value, name, executable_hash), f"{name}: runtime record metadata mismatch")
    environment = read_json(payload / "metadata/environment.json")
    require(all(environment[key] == value[key] for key in ("compiler_sha256", "runtime_sha256")),
            f"{name}: compiler or runtime digest differs from the capture")
    require(files[record]["sha256"] == expected_record_hash, f"{name}: record differs from native replay")
    if expected_record is not None:
        require(value == expected_record, f"{name}: replayed record differs")
    review = "fp3" if name == FP3 else "ho64"
    return binding(files, "bin/fv1d", replay, value["checker_theorem"], value["scientific_revision"], review) | {
        "qualification": {"path": record, "sha256": expected_record_hash, "install_path": install}
    }


def binding(files, executable, replay, theorem, revision, review):
    return {"executable": executable, "executable_sha256": files[executable]["sha256"],
            "replay": replay, "replay_sha256": files[replay]["sha256"],
            "checker_theorem": theorem, "scientific_revision": revision, "review": review}


def method_bindings(payload, files, source):
    executable_hash = files["bin/fv1d"]["sha256"]
    fp3_name = "replay/fp3/replay.json"
    fp3 = read_json(payload / fp3_name)
    require(fp3["executable_sha256"] == executable_hash and fp3["scientific_revision"] == FP3_PIN
            and len(fp3["controls"]) >= 20 and set(fp3["common_ssprk3"]) == {"internal", "external"},
            "FP3 replay differs from the packaged executable or scope")
    for replay in fp3["common_ssprk3"].values():
        result = replay["results"]["a-priori"]
        require(result["status"] == "accepted" and len(result["prefixes"]) == 5
                and result["native_qualification"] == fp3["qualification_sha256"],
                "FP3 replay lost its certified prefixes or record binding")
    environment = read_json(payload / "metadata/environment.json")
    fixture = fp3["fixture_qualification"]
    require(environment["target"] == TARGET and environment["compiler_flags"] == FLAGS
            and all(environment[key] == fixture[key] for key in ("compiler_sha256", "runtime_sha256"))
            and fp3["environment_samples"]
            and read_json(payload / "metadata/runtime-environment.json") == fp3["environment_samples"],
            "FP3 replay environment differs from the native capture")
    methods = {FP3: runtime_binding(payload, FP3, files, fp3_name, fp3["qualification_sha256"], fixture)}
    ho_name = "replay/ho64/replay.json"
    ho = read_json(payload / ho_name)
    require(ho["commit"] == source["commit"] and ho["tree"] == source["tree"]
            and ho["executable_sha256"] == executable_hash
            and ho["scientific_revisions"] == dict.fromkeys(HO64_THEOREMS, HO64_PIN),
            "HO64 replay differs from the packaged source, executable or methods")
    for name, theorem in HO64_THEOREMS.items():
        for case in ("smooth/8", "extrema/8", "exact rational stage enclosure"):
            receipt = ho["replays"].get(f"{name}: {case}")
            require(receipt and receipt["method"] == name and receipt["status"] == "accepted"
                    and receipt["executable_sha256"] == executable_hash
                    and receipt["scientific_revision"] == HO64_PIN and receipt["checker_theorem"] == theorem
                    and receipt["qualification_sha256"] == ho["qualification_sha256"][name] and receipt["prefixes"],
                    f"{name}: missing matching accepted native replay {case}")
        methods[name] = runtime_binding(payload, name, files, ho_name, ho["qualification_sha256"][name])
    for route, (program, checker, theorem_part, count) in MD64_ROUTES.items():
        executable, checker_path = f"bin/{program}", f"bin/{checker}"
        for scheme in RECONSTRUCTIONS:
            directory = f"replay/md64/{route}/{scheme}"
            replay = f"{directory}/checked.json"
            proof = read_json(payload / replay)
            trace = read_json(payload / directory / "native.json")
            theorem = f"CFDLean.Exec.FV.Contracts.Multidimensional.certify{theorem_part}Step_sound"
            require(proof["status"] == "certified" and proof["checker_theorem"] == theorem
                    and proof["executable_sha256"] == files[executable]["sha256"] == trace["executable_sha256"]
                    and proof["case_sha256"] == files[f"{directory}/case.json"]["sha256"] == trace["case_sha256"]
                    and proof["trace_sha256"] == files[f"{directory}/native.json"]["sha256"]
                    and len(proof["prefixes"]) == count and all(len(row["slots"]) == 6 for row in proof["prefixes"])
                    and proof["precision"] in ((1024, 1536) if scheme == "weno-js5" else (160, 320))
                    and trace["reconstruction"] == scheme,
                    f"{route}/{scheme}: wrong MD64 identity or certificate scope")
            methods[f"md64-{route}-{scheme}"] = binding(files, executable, replay, theorem, MD64_PIN, "md64") | {
                "replay_executable": checker_path, "replay_executable_sha256": files[checker_path]["sha256"]
            }
    if includes_f6(source):
        require((payload / "metadata/product-version.txt").read_text().strip() == source["version"],
                "F6 product version differs from the source identity")
        methods.update(f6_methods(payload, files))
    if includes_euler_matrices(source):
        methods.update(euler_methods(payload, files))
    return methods


def includes_f6(source):
    return tuple(map(int, source["version"][1:].split("."))) >= (0, 5, 0)


def includes_euler_matrices(source):
    return tuple(map(int, source["version"][1:].split("."))) >= (0, 6, 0)


def package_binaries(source):
    return F6_BINARIES if includes_f6(source) else BINARIES


def package_reviews(source):
    reviews = RELEASE_REVIEWS | ({"f6": F6_REVIEW} if includes_f6(source) else {})
    if includes_euler_matrices(source):
        reviews.update(EULER_REVIEWS)
    return {key: {"commit": commit, "verdict_sha256": verdict} for key, (commit, verdict) in reviews.items()}


def package_required_files(source):
    files = package_binaries(source) | required_context_files(source["stage"])
    if includes_f6(source):
        files.update({F6_MATRIX, "metadata/product-version.txt", f"{F6_SHARE}/guides/f6-segmented-replay.md",
                      f"{F6_SHARE}/guides/f6-moving-shock.md", f"{F6_SHARE}/guides/upgrade-v0.5.md",
                      "proof/reviews/CONTRACTS/FV-LONG-HORIZON-Acceptance.md",
                      "proof/specifications/CONTRACTS-FV-LONG-HORIZON-results.json",
                      "proof/specifications/CONTRACTS-FV-LONG-HORIZON-bindings.json"})
    if includes_euler_matrices(source):
        files.add("share/cfdlean/f8/guides/upgrade-v0.6.md")
        for family, (guide, scope, freeze, _, _) in EULER_PROOF.items():
            share = f"share/cfdlean/{family}"
            files.update({f"{share}/acceptance-matrix.json", f"{share}/guides/{guide}",
                          f"proof/specifications/CONTRACTS-FV-EULER-{scope}-proposal.md",
                          f"proof/specifications/CONTRACTS-FV-EULER-{scope}-results.json",
                          f"proof/specifications/CONTRACTS-FV-EULER-{scope}-bindings.json",
                          f"proof/reviews/CONTRACTS/{freeze}"})
    return files


def f6_methods(payload, files):
    require(files[F6_MATRIX]["sha256"] == F6_MATRIX_SHA256, "F6 matrix differs from the accepted scope")
    matrix = read_json(payload / F6_MATRIX)
    expected_cases = {row["case"] for row in matrix["rows"] if row.get("case")}
    installed_cases = {name for name in files if name.startswith(f"{F6_SHARE}/") and name.endswith(".json")}
    require(installed_cases == expected_cases | {F6_MATRIX}, "F6 installed case membership differs from the matrix")
    fixture_hashes = {name: files[name]["sha256"] for name in expected_cases}
    require(hashlib.sha256(canonical_json(fixture_hashes)).hexdigest() == F6_CASES_SHA256,
            "F6 installed case bytes differ from the accepted fixtures")
    rows = {row["id"]: row for row in matrix["rows"] if row["kind"] == "installed"}
    receipts = {f"replay/f6/{row_id}.json" for row_id in rows}
    require(receipts == {name for name in files if name.startswith("replay/f6/")},
            "F6 qualification receipts are incomplete or unexpected")
    methods = {}
    for row_id, row in rows.items():
        replay = f"replay/f6/{row_id}.json"
        receipt = read_json(payload / replay)
        command = row["commands"][2]
        executable = command[0]
        expected = row["expected"]
        case = read_json(payload / row["case"])
        program = Path(executable).name
        model = case["model"]["name"]
        config = case["segmented_certificate"]
        require(receipt["row"] == row_id and [item["argv"] for item in receipt["metrics"]] == row["commands"]
                and all(item["exit"] == 0 and item["timed_out"] is False for item in receipt["metrics"]),
                f"{row_id}: F6 command receipt mismatch")
        checked = receipt["observed"][2]
        audit = receipt["native_audit"]
        require(checked["schema_version"] == 1 and checked["status"] == "certified"
                and checked["executable_sha256"] == files[executable]["sha256"]
                and checked["case_sha256"] == files[row["case"]]["sha256"]
                and checked["prefix"] == audit["recorded_steps"] == expected["requested_steps"]
                and Fraction(checked["exact_time"]) == Fraction(audit["exact_time"]) == Fraction(expected["exact_time"])
                and checked["last_segment_sha256"] == audit["last_segment_sha256"] and checked["fallback"] is None,
                f"{row_id}: F6 certified trajectory differs from the packaged case or executable")
        for field in ("weighted_l1_upper", "max_component_error_upper", "stage_cfl_upper"):
            if field in expected:
                require(Fraction(checked[field]) <= Fraction(expected[field]), f"{row_id}: F6 {field} exceeds budget")
        if "max_width_upper" in expected:
            require(Fraction(checked["max_width"]) <= Fraction(expected["max_width_upper"]),
                    f"{row_id}: F6 width exceeds budget")
        if "density_and_pressure_floor" in expected:
            floor = Fraction(expected["density_and_pressure_floor"])
            require(Fraction(checked["density_lower"]) >= floor and Fraction(checked["pressure_lower"]) >= floor,
                    f"{row_id}: F6 thermodynamic margin differs")
        if "minimum_effective_high_order_transfers_different_from_first_order" in expected:
            transfers = audit["effective_muscl"]
            require(transfers["differing_faces"] >= expected["minimum_effective_high_order_transfers_different_from_first_order"]
                    and Fraction(transfers["maximum_flux_difference"]) >= Fraction(expected["minimum_absolute_transfer_difference"]),
                    f"{row_id}: F6 effective transfers are missing")
        if "requested_method" in expected:
            require(checked["requested_method"] == checked["actual_method"] == expected["requested_method"],
                    f"{row_id}: F6 actual method differs")
        checker = F6_CHECKERS[program, model]
        if config["strategy"] == "weighted-l1-shadow":
            require(checked["strategy"] == config["strategy"], f"{row_id}: F6 shadow strategy differs")
            checker = "burgersLineShadowSegments_sound"
        elif config.get("pde_benchmark"):
            require(checked["physical_exact_time"] == expected["physical_exact_time"]
                    and checked["boundary_validity"] == "pending" and checked["pde_error_status"] == "not_computed",
                    f"{row_id}: F6 moving-shock scope differs")
        methods[f"f6-{row_id}"] = binding(files, executable, replay,
            "CFDLean.Exec.FV.Contracts.LongHorizon." + checker, F6_REVISION, "f6") | {
                "case": row["case"], "case_sha256": files[row["case"]]["sha256"],
                "covered_steps": checked["prefix"], "exact_unit_time": checked["exact_time"],
                "method": checked["actual_method"], "strategy": config["strategy"],
            }
    return methods


def time_word(time):
    return str(int.from_bytes(struct.pack(">d", float(time)), "big"))


def decode_time_word(word):
    require(isinstance(word, str) and re.fullmatch(r"[0-9]{1,20}", word), "invalid Euler time word")
    bits = int(word)
    require(bits < 2**64 and (bits >> 52) & 0x7ff != 0x7ff, "non-finite Euler time word")
    return Fraction(struct.unpack(">d", bits.to_bytes(8, "big"))[0])


def check_euler_face_schedule(report, expected, row_id):
    steps = report["steps"]
    target = Fraction(expected["target_time"])
    increments = [decode_time_word(step["dt_word"]) for step in steps]
    total = sum(increments)
    require(all(dt > 0 for dt in increments) and Fraction(report["decoded_final_time"]) == total
            and abs(total - target) <= Fraction(1, 2**50)
            and steps[-1]["time_word"] == time_word(target),
            f"{row_id}: F7 advance differs from the packaged case")


def check_euler_boundary_schedule(case, run, row_id):
    time = case["time"]
    dt = Fraction(time["dt"])
    steps = run["steps"]
    integrator = time["integrator"]
    labels = [0] if integrator == "fe" else [0, 1, 2, 3, 4]
    require(time["policy"] == "fixed" and dt > 0 and len(steps) == time["steps"],
            f"{row_id}: F8 fixed schedule differs from the packaged case")
    for index, step in enumerate(steps):
        start = index * dt
        require(type(step["step"]) is int and step["step"] == index
                and Fraction(step["start_time_exact"]) == start
                and step["start_time_word"] == time_word(start) and step["dt_word"] == time_word(dt),
                f"{row_id}: F8 native step schedule differs from the packaged case")
        stages = step["native"]["stages"]
        require(all(type(stage["label"]) is int for stage in stages)
                and [stage["label"] for stage in stages] == labels,
                f"{row_id}: F8 stage order differs from the packaged case")
        reference = step["reference"]
        reference_stages = reference["stages"]
        require(reference["level"] == "per-step-real"
                and all(type(stage["label"]) is int for stage in reference_stages)
                and [stage["label"] for stage in reference_stages] == labels,
                f"{row_id}: F8 reference stage order differs from the packaged case")
        for stage, real in zip(stages, reference_stages, strict=True):
            label = stage["label"]
            if label in {2, 4}:
                require(stage["kind"] == "blend" and "boundary" not in stage and "time" not in real,
                        f"{row_id}: F8 invalid SSPRK3 blend stage")
            else:
                stage_time = start + {0: 0, 1: 1, 3: Fraction(1, 2)}[label] * dt
                require("kind" not in stage and "boundary" in stage and stage["time_word"] == time_word(stage_time),
                        f"{row_id}: F8 native stage time differs from the packaged case")
                require(Fraction(real["time"]) == stage_time,
                        f"{row_id}: F8 reference stage time differs from the packaged case")
    end = time["steps"] * dt
    require(Fraction(run["time_exact"]) == end and run["time_word"] == time_word(end),
            f"{row_id}: F8 final time differs from the packaged case")


def euler_methods(payload, files):
    methods = {}
    for family, (kind, theorem, matrix_hash, cases_hash) in EULER_SCOPES.items():
        _, scope, _, bindings_hash, results_hash = EULER_PROOF[family]
        bindings_path = f"proof/specifications/CONTRACTS-FV-EULER-{scope}-bindings.json"
        results_path = f"proof/specifications/CONTRACTS-FV-EULER-{scope}-results.json"
        require(files[bindings_path]["sha256"] == bindings_hash,
                f"{family}: theorem map differs from the accepted scope")
        require(files[results_path]["sha256"] == results_hash,
                f"{family}: result map differs from the accepted scope")
        bindings = read_json(payload / bindings_path)
        require(theorem in {result["theorem"] for result in bindings["results"]},
                f"{family}: package theorem is absent from the accepted bindings")
        share = f"share/cfdlean/{family}"
        matrix_path = f"{share}/acceptance-matrix.json"
        require(files[matrix_path]["sha256"] == matrix_hash, f"{family}: matrix differs from the accepted scope")
        matrix = read_json(payload / matrix_path)
        cases = {row["case"] for row in matrix["rows"]}
        installed = {name for name in files if name.startswith(f"{share}/") and name.endswith(".json")}
        require(installed == cases | {matrix_path}, f"{family}: installed cases differ from the accepted scope")
        case_digests = {name: files[name]["sha256"] for name in cases}
        require(hashlib.sha256(canonical_json(case_digests)).hexdigest() == cases_hash,
                f"{family}: installed case bytes differ from the accepted fixtures")
        rows = [row for row in matrix["rows"] if row["kind"] == kind]
        suffixes = (".json", ".report.json") if family == "f7" else (".json", ".trace.json", ".verified.json")
        expected = {f"replay/{family}/{row['id']}{suffix}" for row in rows for suffix in suffixes}
        require(expected == {name for name in files if name.startswith(f"replay/{family}/")},
                f"{family}: qualification receipts are incomplete or unexpected")
        capture_root = None
        for row in rows:
            row_id = row["id"]
            stem = f"replay/{family}/{row_id}"
            replay = f"{stem}.json"
            receipt = read_json(payload / replay)
            exe = "bin/" + Path(row["driver"]).name
            case_path = row["case"]
            executable_hash = files[exe]["sha256"]
            case_hash = case_digests[case_path]
            require(receipt.get("row", receipt.get("id")) == row_id
                    and receipt["executable_sha256"] == executable_hash
                    and receipt["case_sha256"] == case_hash,
                    f"{row_id}: receipt is from a different case or native executable")
            for command, expected_argv in zip(receipt["commands"][:2], row["commands"], strict=True):
                argv = command["argv"]
                if family == "f8" and len(argv) == len(expected_argv):
                    # Only the executable and case paths are qualified by the installation root.
                    observed_root = Path(argv[0]).parent.parent
                    if capture_root is None:
                        capture_root = observed_root
                    require(capture_root.is_absolute() and ".." not in capture_root.parts
                            and argv[0] == str(capture_root / exe)
                            and argv[2] == str(capture_root / case_path),
                            f"{row_id}: command paths do not share the captured installation root")
                    argv = [exe, argv[1], case_path, *argv[3:]]
                require(argv == expected_argv and command["exit_code"] == 0,
                        f"{row_id}: receipt is missing a successful frozen command")
            if family == "f7":
                verified = receipt["result"]
                report_path = f"{stem}.report.json"
                report = read_json(payload / report_path)
                metrics = receipt["metrics"]
                expected_row = row["expected"]
                integrator = "forward-euler" if row["integrator"] == "fe" else row["integrator"]
                fields = {
                    "status": "accepted", "case_sha256": case_hash, "executable_sha256": executable_hash,
                    "schema_version": 1, "dimension": row["dimension"], "integrator": integrator,
                    "requested_policy": row["policy"], "actual_policy": row["policy"],
                    "probe_encoding": "ordered-coefficient-and-outcome-v1",
                    "guarantee": "exact-real-fe-and-ssprk3-face-evidence",
                    "steps_verified": len(report["steps"]),
                }
                require(receipt["kind"] == kind and receipt["report_sha256"] == files[report_path]["sha256"]
                        and verified["verified"] is True
                        and all(type(record[key]) is type(value) and record[key] == value
                                for record in (report, verified) for key, value in fields.items())
                        and fields["steps_verified"] >= expected_row.get("minimum_steps", 1)
                        and metrics["first_stop"] is None
                        and Fraction(metrics["recorded_time"]) == Fraction(expected_row["target_time"])
                        and Fraction(metrics["stage_cfl"])
                            <= Fraction(expected_row.get("maximum_native_normalized_cfl", "1/2")),
                        f"{row_id}: missing accepted F7 replay at the declared scope")
                check_euler_face_schedule(report, expected_row, row_id)
                details = {"level": verified["guarantee"], "policy": verified["actual_policy"],
                           "integrator": integrator, "covered_steps": verified["steps_verified"],
                           "report": report_path, "report_sha256": files[report_path]["sha256"]}
            else:
                trace_file, verified_file = f"{stem}.trace.json", f"{stem}.verified.json"
                trace = read_json(payload / trace_file)
                run = trace["run"]
                run_bytes = json.dumps(run, sort_keys=True, ensure_ascii=False, allow_nan=False,
                                       separators=(",", ":")).encode()
                verified = read_json(payload / verified_file)
                config = row["configuration"]
                integrator = "forward-euler" if config["integrator"] == "fe" else config["integrator"]
                require(type(trace["schema_version"]) is type(verified["schema_version"]) is int
                        and trace["schema_version"] == verified["schema_version"] == 1
                        and type(run["prefix"]) is type(verified["steps_verified"]) is int
                        and trace["status"] == "complete" and verified["status"] == "verified"
                        and run["evidence"] == "per-step-real" and verified["level"] == "per-step-real-and-native-replay"
                        and run["case_sha256"] == case_hash and run["executable_sha256"] == executable_hash
                        and run["mesh"]["dimension"] == row["dimension"]
                        and run["boundary_policy"] == "euler-physical-v1"
                        and run["method_used"] == run["method_requested"] == integrator
                        and run["reconstruction_used"] == run["reconstruction_requested"] == "first-order"
                        and run["flux"] == "rusanov"
                        and len(run["steps"]) == run["prefix"] == verified["steps_verified"] == config["steps"]
                        and Fraction(run["time_exact"]) == Fraction(row["expected"]["time"])
                        and trace["trace_sha256"] == verified["trace_sha256"] == hashlib.sha256(run_bytes).hexdigest()
                        and receipt["result"]["trace_file_sha256"] == files[trace_file]["sha256"],
                        f"{row_id}: missing verified F8 replay at the declared scope")
                check_euler_boundary_schedule(read_json(payload / case_path), run, row_id)
                details = {"level": verified["level"], "integrator": integrator,
                           "covered_steps": verified["steps_verified"], "exact_time": run["time_exact"],
                           "trace": trace_file, "trace_sha256": files[trace_file]["sha256"],
                           "verified": verified_file, "verified_sha256": files[verified_file]["sha256"]}
            methods[f"{family}-{row_id}"] = binding(files, exe, replay, theorem, EULER_REVIEWS[family][0], family) | details | {
                "case": case_path, "case_sha256": case_hash, "theorem_map": bindings_path,
                "result_map": results_path, "replay_wall_seconds": row["wall_seconds_cap"],
            }
    return methods


def inventory(payload):
    source = source_metadata(payload)
    binaries = package_binaries(source)
    files = {}
    for path in sorted(payload.rglob("*")):
        name = path.relative_to(payload).as_posix()
        require(safe_member(name) and not path.is_symlink(), f"unsafe payload member {name}")
        if path.is_dir():
            continue
        allowed_share = includes_f6(source) and name.startswith(f"{F6_SHARE}/")
        if includes_euler_matrices(source):
            allowed_share |= any(name.startswith(f"share/cfdlean/{family}/") for family in EULER_SCOPES)
        require(path.is_file() and (name in binaries or allowed_share or name.split("/", 1)[0] in
                {"metadata", "logs", "proof", "records", "replay"}), f"unexpected payload member {name}")
        files[name] = {"sha256": sha256(path), "size": path.stat().st_size,
                       "mode": 0o755 if name in binaries else 0o644}
    return files


def write_archive(output, payload, files):
    with output.open("wb") as stream, gzip.GzipFile(filename="", mode="wb", fileobj=stream, mtime=0, compresslevel=3) as zipper:
        with tarfile.open(fileobj=zipper, mode="w|", format=tarfile.PAX_FORMAT) as archive:
            for name, info in sorted(files.items()):
                entry = tarfile.TarInfo(name)
                entry.mode, entry.size = info["mode"], info["size"]
                with (payload / name).open("rb") as member:
                    archive.addfile(entry, member)


def verify_euler_replay(payload, method, wall_seconds):
    """Check exact staged evidence before signing, without running code in the installer."""
    require(os.geteuid() != 0, "Euler package replay requires an unprivileged packer")
    family = method["review"]
    evidence = "report" if family == "f7" else "trace"
    name = "f7-face-report.json" if family == "f7" else "f8-trace.json"
    receipt = "replay" if family == "f7" else "verified"
    receipt_bytes = (payload / method[receipt]).read_bytes()
    require(hashlib.sha256(receipt_bytes).hexdigest() == method[f"{receipt}_sha256"],
            "Euler replay receipt changed during assembly")
    expected = decode_json(receipt_bytes)
    if family == "f7":
        expected = expected["result"]

    with tempfile.TemporaryDirectory(prefix=f"cfdlean-pack-{family}-") as folder:
        work = Path(folder)
        for key, local in (("executable", "driver"), ("case", "case.json"), (evidence, name)):
            dest = work / local
            shutil.copyfile(payload / method[key], dest)
            require(sha256(dest) == method[f"{key}_sha256"], f"Euler replay {key} changed during assembly")
        executable = work / "driver"
        executable.chmod(0o500)
        command = ["bwrap", "--die-with-parent", "--unshare-net", "--ro-bind", "/", "/",
                   "--proc", "/proc", "--dev", "/dev", "--chdir", str(work),
                   str(executable), "--case", "case.json", f"--{family}-verify", "."]
        try:
            result = subprocess.run(command, capture_output=True, timeout=wall_seconds,
                                    env={"PATH": "/usr/bin:/bin", "LEAN_NUM_THREADS": "1", "LC_ALL": "C"})
        except subprocess.TimeoutExpired as failure:
            raise QualificationError(f"{method['replay']}: native replay exceeded its frozen wall limit") from failure
        require(result.returncode == 0,
                f"{method['replay']}: native replay refused: {result.stdout.decode(errors='replace').strip()}"
                f" {result.stderr.decode(errors='replace').strip()}")
        require(canonical_json(decode_json(result.stdout)) == canonical_json(expected),
                f"{method['replay']}: native replay differs from the captured receipt")


def pack(payload, output, valid_from, expires):
    require(payload.is_dir() and not output.exists(), "use an existing payload and a new output directory")
    require(utc_time(valid_from) < utc_time(expires), "invalid signed validity interval")
    source = source_metadata(payload)
    files = inventory(payload)
    missing = package_required_files(source) - files.keys()
    require(not missing, "missing required payload members: " + ", ".join(sorted(missing)))
    methods = method_bindings(payload, files, source)
    for method in methods.values():
        if method["review"] in EULER_SCOPES:
            verify_euler_replay(payload, method, method["replay_wall_seconds"])
    recorded = {data["qualification"]["path"] for data in methods.values() if "qualification" in data}
    require(recorded == {name for name in files if name.startswith("records/")}, "unexpected runtime records")
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".qualified-pack-", dir=output.parent) as temp:
        staging = Path(temp) / "bundle"
        staging.mkdir()
        archive = staging / "payload.tar.gz"
        write_archive(archive, payload, files)
        # Re-read the emitted members to bind the final bytes, even if an input changed during assembly.
        with tarfile.open(archive, "r:gz") as payload_archive:
            for member in payload_archive:
                with payload_archive.extractfile(member) as stream:
                    require(hashlib.file_digest(stream, "sha256").hexdigest() == files[member.name]["sha256"],
                            f"input changed during packaging: {member.name}")
        manifest = {
            "schema_version": 1, "source": source, "target": TARGET,
            "valid_from": valid_from, "expires": expires,
            "publication": "private distribution" if source["stage"] == "tagged" else "not for distribution",
            "archive": {"name": archive.name, "size": archive.stat().st_size, "sha256": sha256(archive)},
            "files": files, "methods": methods,
            "scientific_reviews": package_reviews(source),
        }
        (staging / "manifest.json").write_bytes(canonical_json(manifest))
        staging.rename(output)
    return manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("payload", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--valid-from", required=True)
    parser.add_argument("--expires", required=True)
    args = parser.parse_args()
    try:
        manifest = pack(args.payload, args.output, args.valid_from, args.expires)
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(f"qualification package refused: {error}", file=sys.stderr)
        return 1
    print(json.dumps({"archive_sha256": manifest["archive"]["sha256"], "stage": manifest["source"]["stage"],
                      "methods": sorted(manifest["methods"])}, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
