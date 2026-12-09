"""Record the compiled historical E1 and shared U3 controls from one runner."""

import hashlib
import json
from pathlib import Path
import platform
import subprocess


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def output(command):
    return subprocess.check_output(command, text=True).strip()


legacy_command = [".lake/build/bin/e1NativeReplay"]
shared_command = [".lake/build/bin/e1SharedReplay"]
legacy_words = json.loads(output(legacy_command).removeprefix("#"))
shared = json.loads(output(shared_command))
expected_bits = ["3feaaaaaaaaaaaab", "3ff1555555555556", "3ff1555555555555"]
if legacy_words != shared["output_words"] or legacy_words != [int(word, 16) for word in expected_bits]:
    raise SystemExit("The compiled E1 controls disagree with the independent words")

manifest = json.loads(Path("lake-manifest.json").read_text())
print(json.dumps({
    "candidate": output(["git", "rev-parse", "HEAD"]),
    "lean": output(["lean", "--version"]),
    "platform": f"{platform.system()} {platform.machine()}",
    "mathlib_revision": next(package["rev"] for package in manifest["packages"] if package["name"] == "mathlib"),
    "lake_manifest_sha256": digest("lake-manifest.json"),
    "build_command": ["lake", "build", "--wfail", "e1NativeReplay", "e1SharedReplay"],
    "commands": {"legacy": legacy_command, "shared": shared_command},
    "executable_sha256": {"legacy": digest(legacy_command[0]), "shared": digest(shared_command[0])},
    "exit_status": 0,
    "output_bits_hex": expected_bits,
    "extra_cases": shared["extra_cases"],
    "rejected_cases": shared["rejected_cases"],
}, indent=2))
