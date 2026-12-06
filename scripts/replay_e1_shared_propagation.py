"""Record the native E1P propagation controls from one runner."""

import hashlib
import json
from pathlib import Path
import platform
import subprocess
import sys


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def output(command):
    return subprocess.check_output(command, text=True).strip()


legacy_command = [".lake/build/bin/e1PropagationReplay"]
shared_command = [".lake/build/bin/e1SharedPropagationReplay"]
oracle_command = ["python3", "benchmarks/ReviewCases/e1p_propagation_oracle.py"]
subprocess.run(legacy_command, check=True, stdout=sys.stderr)
subprocess.run(oracle_command, check=True, stdout=sys.stderr)
shared = json.loads(output(shared_command))
# Pack the long trace in cell order, with exactly 16 hex digits per word.
for case in shared["cases"].values():
    case["successor_bits_hex"] = [
        "".join(f"{word:016x}" for word in step) for step in case.pop("output_words")
    ]

manifest = json.loads(Path("lake-manifest.json").read_text())
print(json.dumps({
    "candidate": sys.argv[1],
    "tested_tree": output(["git", "rev-parse", "HEAD^{tree}"]),
    "lean": output(["lean", "--version"]),
    "platform": f"{platform.system()} {platform.machine()}",
    "mathlib_revision": next(package["rev"] for package in manifest["packages"] if package["name"] == "mathlib"),
    "lake_manifest_sha256": digest("lake-manifest.json"),
    "build_command": ["lake", "build", "--wfail", "e1PropagationReplay", "e1SharedPropagationReplay"],
    "commands": {"legacy": legacy_command, "shared": shared_command, "oracle": oracle_command},
    "executable_sha256": {"legacy": digest(legacy_command[0]), "shared": digest(shared_command[0])},
    "exit_status": 0,
    **shared,
}, indent=2))
