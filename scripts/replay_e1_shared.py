"""Record the compiled historical E1 and shared U3 controls from one runner."""

import hashlib
import json
from pathlib import Path
import platform
import subprocess
import sys

import replay_e1_shared_interval as dyadic


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def output(command):
    return subprocess.check_output(command, text=True).strip()


def main(candidate, archive):
    tested_checkout = output(["git", "rev-parse", "HEAD"])
    tested_tree = output(["git", "rev-parse", "HEAD^{tree}"])
    if tested_tree != output(["git", "rev-parse", f"{candidate}^{{tree}}"]):
        raise ValueError("The compiled E1 checkout differs from the candidate tree")
    legacy_command = [dyadic.archive_source(archive).with_name("e1NativeReplay")]
    shared_command = [".lake/build/bin/e1SharedReplay"]
    legacy_words = json.loads(output(legacy_command).removeprefix("#"))
    shared = json.loads(output(shared_command))
    frozen_path = Path("evidence/E1/u3-shared-native-replay.json")
    if frozen_path.read_bytes() != (Path(archive) / frozen_path).read_bytes():
        raise ValueError("The accepted E1 replay differs from the pinned archive")
    frozen = json.loads(frozen_path.read_bytes())
    expected_bits = frozen["output_bits_hex"]
    if (legacy_words != shared["output_words"] or legacy_words != [int(word, 16) for word in expected_bits]
            or shared["extra_cases"] != frozen["extra_cases"] or shared["rejected_cases"] != frozen["rejected_cases"]):
        raise ValueError("The compiled E1 words and budget controls differ from the accepted replay")

    manifest = json.loads(Path("lake-manifest.json").read_text())
    print(json.dumps({
        "candidate": candidate,
        "tested_checkout": tested_checkout,
        "lean": output(["lean", "--version"]),
        "platform": f"{platform.system()} {platform.machine()}",
        "mathlib_revision": next(package["rev"] for package in manifest["packages"] if package["name"] == "mathlib"),
        "lake_manifest_sha256": digest("lake-manifest.json"),
        "tested_tree": tested_tree,
        "archive_revision": dyadic.ARCHIVE_REVISION,
        "archive_tree": dyadic.ARCHIVE_TREE,
        "build_commands": {
            "legacy": ["lake", "build", "--wfail", "e1NativeReplay"],
            "shared": ["lake", "build", "--wfail", "e1SharedReplay"],
        },
        "commands": {"legacy": list(map(str, legacy_command)), "shared": shared_command},
        "executable_sha256": {"legacy": digest(legacy_command[0]), "shared": digest(shared_command[0])},
        "exit_status": 0,
        "output_bits_hex": expected_bits,
        "extra_cases": shared["extra_cases"],
        "rejected_cases": shared["rejected_cases"],
    }, indent=2))


if __name__ == "__main__":
    main(*sys.argv[1:])
