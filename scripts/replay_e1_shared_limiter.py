"""Record the native E1M limiter checks and the frozen independent oracle."""

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import platform
import runpy
import subprocess
import sys

LEGACY = ".lake/build/bin/e1LimiterReplay"
SHARED = ".lake/build/bin/e1SharedLimiterReplay"
ORACLE = "benchmarks/ReviewCases/e1m_limiter_oracle.py"
BUILD = ["lake", "build", "--wfail", "e1LimiterReplay", "e1SharedLimiterReplay"]
COMMANDS = {"legacy": [LEGACY], "shared": [SHARED], "oracle": ["python3", ORACLE]}


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def output(command):
    return subprocess.check_output(command, text=True).strip()


def fraction(value):
    b = Fraction(value)
    return f"{b.numerator}/{b.denominator}"


def oracle_observation():
    oracle = runpy.run_path(ORACLE)
    native_step, exact_step, words = (oracle[name] for name in ("native_step", "exact_step", "words"))

    def observe(limiter, dx, dt, state):
        return {
            "words": list(words(native_step(limiter, dx, dt, state))),
            "rational_cells": list(map(fraction, exact_step(limiter, dx, dt, state))),
        }

    h = 2.0**-540
    q = Fraction(h)
    budget = 3 * q / 16
    return {
        "rounded": {limiter: observe(limiter, 3.0, 0.0625, oracle["ROUNDED_STATE"])
                    for limiter in oracle["LIMITERS"]},
        "underflow": {limiter: observe(limiter, h, 0.0625, (0.0, h, 2*h, 0.0)) | {
            "float_positive_guard": h * h > 0,
            "rational_positive_guard": q * q > 0,
            "accepted_budget": fraction(budget), "rejected_budget": fraction(budget / 2),
        } for limiter in ("vanLeer", "vanAlbada")},
    }


def compare_oracle(shared, oracle):
    rounded = {limiter: {key: observation[key] for key in ("words", "rational_cells")}
               for limiter, observation in shared["rounded"].items()}
    if oracle != {"rounded": rounded, "underflow": shared["underflow"]}:
        raise ValueError("compiled limiter replay differs from the independent oracle")


def main(candidate):
    subprocess.run(COMMANDS["legacy"], check=True, stdout=sys.stderr)
    subprocess.run(COMMANDS["oracle"], check=True, stdout=sys.stderr)
    shared = json.loads(output(COMMANDS["shared"]))
    for cases in shared.values():
        for case in cases.values():
            case["words"] = [f"{word:016x}" for word in case["words"]]
    oracle = oracle_observation()
    compare_oracle(shared, oracle)
    manifest = json.loads(Path("lake-manifest.json").read_text())
    print(json.dumps({
        "candidate": candidate,
        "tested_tree": output(["git", "rev-parse", "HEAD^{tree}"]),
        "lean": output(["lean", "--version"]),
        "platform": f"{platform.system()} {platform.machine()}",
        "mathlib_revision": next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"),
        "lake_manifest_sha256": digest("lake-manifest.json"),
        "build_command": BUILD, "commands": COMMANDS,
        "executable_sha256": {"legacy": digest(LEGACY), "shared": digest(SHARED)},
        "exit_status": 0, "oracle": oracle, "shared": shared,
    }, indent=2))


if __name__ == "__main__":
    main(sys.argv[1])
