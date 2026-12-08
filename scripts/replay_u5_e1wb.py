"""Qualify the U5 restart checker against the pinned shared E1W-B executable."""

from fractions import Fraction
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tarfile

import replay_e1_shared_restart as restart

BASELINE = "37934e310edd24b2018511851de501654d5d885b"
BUILD = ["lake", "build", "--wfail", "e1SharedWBReplay"]
RAW_FILES = ("words.txt", "baseline-prefixes.txt", "candidate-prefixes.txt")


def ratios(report):
    return {case: str(Fraction(report["shared"][case]["checker_ns"], report["legacy"][case]["checker_ns"]))
            for case in sorted(restart.ACCEPTED)}


def main(root, baseline):
    old, old_prefixes, old_words, old_errors, old_controls = restart.observe(root / "baseline-prefixes.txt")
    new, new_prefixes, new_words, new_errors, new_controls = restart.observe(root / "candidate-prefixes.txt")
    restart.require((old_prefixes, old_words, old_errors, old_controls)
                    == (new_prefixes, new_words, new_errors, new_controls),
                    "U5 E1W-B words, exact prefixes or ordered controls differ")
    restart.require(new_controls == ["control-stage 2 radius-sensitive", "exact controls passed"],
                    "the stage-local rejection or exact controls did not finish")
    candidate = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    tree = lambda revision: subprocess.check_output(
        ["git", "rev-parse", revision + "^{tree}"], text=True).strip()
    restart.require(subprocess.check_output(["git", "-C", baseline, "rev-parse", "HEAD"],
                                           text=True).strip() == BASELINE, "wrong frozen baseline")
    report = {
        "candidate": candidate, "tested_tree": tree(candidate),
        "baseline_revision": BASELINE, "baseline_tree": tree(BASELINE),
        "lean": subprocess.check_output(["lean", "--version"], text=True).strip(),
        "platform": f"{platform.system()} {platform.machine()}",
        "runner": {"image": os.environ.get("ImageOS"), "version": os.environ.get("ImageVersion")},
        "build_command": BUILD,
        "executable_sha256": {"baseline": restart.digest(baseline / restart.SHARED),
                              "candidate": restart.digest(restart.SHARED)},
        "legacy": old, "shared": new, "control_rejections": new_errors, "controls": new_controls,
        "observations": {name: restart.observation(new_prefixes.get(name, []), rows)
                         for name, rows in new_words.items()},
        "raw_sha256": {name: restart.digest(root / name) for name in RAW_FILES},
    }
    restart.check_oracle(report)
    report["ratios"] = ratios(report)
    with tarfile.open(root / "native-outputs.tar.gz", "w:gz") as archive:
        for name in RAW_FILES:
            archive.add(root / name, arcname=name)
    report["artifact_sha256"] = restart.digest(root / "native-outputs.tar.gz")
    (root / "u5-e1w-b-paired-replay.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
