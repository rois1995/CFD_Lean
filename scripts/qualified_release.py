"""Assemble and describe a scoped native CFD_Lean release bundle."""

import argparse
from datetime import datetime, timezone
import gzip
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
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
    return methods


def inventory(payload):
    files = {}
    for path in sorted(payload.rglob("*")):
        name = path.relative_to(payload).as_posix()
        require(safe_member(name) and not path.is_symlink(), f"unsafe payload member {name}")
        if path.is_dir():
            continue
        require(path.is_file() and (name in BINARIES or name.split("/", 1)[0] in
                {"metadata", "logs", "proof", "records", "replay"}), f"unexpected payload member {name}")
        files[name] = {"sha256": sha256(path), "size": path.stat().st_size,
                       "mode": 0o755 if name in BINARIES else 0o644}
    return files


def write_archive(output, payload, files):
    with output.open("wb") as stream, gzip.GzipFile(filename="", mode="wb", fileobj=stream, mtime=0, compresslevel=3) as zipper:
        with tarfile.open(fileobj=zipper, mode="w|", format=tarfile.PAX_FORMAT) as archive:
            for name, info in sorted(files.items()):
                entry = tarfile.TarInfo(name)
                entry.mode, entry.size = info["mode"], info["size"]
                with (payload / name).open("rb") as member:
                    archive.addfile(entry, member)


def pack(payload, output, valid_from, expires):
    require(payload.is_dir() and not output.exists(), "use an existing payload and a new output directory")
    require(utc_time(valid_from) < utc_time(expires), "invalid signed validity interval")
    source = source_metadata(payload)
    files = inventory(payload)
    missing = (BINARIES | required_context_files(source["stage"])) - files.keys()
    require(not missing, "missing required payload members: " + ", ".join(sorted(missing)))
    methods = method_bindings(payload, files, source)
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
            "scientific_reviews": {key: {"commit": commit, "verdict_sha256": verdict}
                                   for key, (commit, verdict) in RELEASE_REVIEWS.items()},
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
