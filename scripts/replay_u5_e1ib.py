"""Compare the compiled direct interval checker against the pinned U4 control."""
from fractions import Fraction
import json
import os
from pathlib import Path
import platform
import struct
import sys

import replay_e1_shared_interval as shared

BASELINE = "8cdd8872dacdf6855c38f09c754e989a4fb19f54"
CONTROL = "benchmarks/E1DirectIntervalReplay.lean"
TARGET = "e1DirectIntervalReplay"
DIRECT = f".lake/build/bin/{TARGET}"
REGISTRATION = (
    f'\n[[lean_exe]]\nname = "{TARGET}"\nsrcDir = "benchmarks"\nroot = "E1DirectIntervalReplay"\n'
).encode()
BUILD = [*shared.BUILD, TARGET]
BASELINE_BUILD = ["lake", "build", "--wfail", "e1SharedIntervalReplay", TARGET]


def comparison(report):
    """Check all paired observations and compute exact candidate/baseline timing ratios."""
    old, new, legacy, oracle = (report[key] for key in ("baseline", "direct", "legacy", "oracle"))
    shared.compare_observations(legacy, old, oracle)
    shared.compare_observations(legacy, new, oracle)
    if {key: value for key, value in old.items() if key != "cost"} != {
        key: value for key, value in new.items() if key != "cost"
    }:
        raise ValueError("The direct checker differs from the original shared controls")
    endpoints = report["direct_endpoints"]
    if (endpoints != report["baseline_endpoints"]
            or endpoints["zero_boundary"] is not True or endpoints["late_stage_failure"] is not True
            or {key: len(endpoints[key]) for key in ("FE", "SSPRK3")} != {"FE": 3, "SSPRK3": 2}):
        raise ValueError("The compiled endpoint or arithmetic controls differ")
    for row in oracle["short"]:
        cells = endpoints[row["method"]][row["prefix"] - 1]
        widths, bounds = [], []
        for (lo, hi), word in zip(cells, row["words"], strict=True):
            low, high = Fraction(lo), Fraction(hi)
            exact_word = Fraction.from_float(struct.unpack(">d", bytes.fromhex(word))[0])
            if low > high:
                raise ValueError("An enclosure reverses its endpoints")
            widths.append(high - low)
            bounds.append(max(abs(exact_word - low), abs(exact_word - high)))
        if (max(widths) != Fraction(row["width"]) or max(bounds) != Fraction(row["interval_cell"])
                or 3 * sum(bounds) != Fraction(row["interval_L1"])):
            raise ValueError("The compiled endpoints do not produce the frozen oracle bounds")
    ratios = []
    for before, after in zip(old["cost"], new["cost"], strict=True):
        timings = before["checker_ns"], after["checker_ns"]
        if any(type(ns) is not int or ns <= 0 for ns in timings):
            raise ValueError("Missing paired positive checker timings")
        ratios.append(shared.fraction(Fraction(after["checker_ns"], before["checker_ns"])))
    return ratios


def main(candidate, baseline, archive):
    baseline = Path(baseline)
    files = {
        "legacy": shared.archive_source(archive), "direct": shared.SHARED, "direct_endpoints": DIRECT,
        "baseline": str(baseline / shared.SHARED), "baseline_endpoints": str(baseline / DIRECT),
    }
    report = {
        "candidate": candidate,
        "tested_tree": shared.output(["git", "rev-parse", "HEAD^{tree}"]),
        "archive_revision": shared.ARCHIVE_REVISION,
        "archive_tree": shared.ARCHIVE_TREE,
        "baseline_revision": shared.output(["git", "-C", str(baseline), "rev-parse", "HEAD"]),
        "baseline_tree": shared.output(["git", "-C", str(baseline), "rev-parse", "HEAD^{tree}"]),
        "lean": shared.output(["lean", "--version"]),
        "platform": f"{platform.system()} {platform.machine()}",
        "runner_image": os.environ.get("ImageVersion", ""),
        "lake_manifest_sha256": shared.digest("lake-manifest.json"),
        "fixture_sha256": shared.digest(CONTROL),
        "build_commands": {"candidate": [*shared.LIVE_BUILD, TARGET],
                           "baseline": BASELINE_BUILD, "archive": shared.ARCHIVE_BUILD},
        "executable_sha256": {name: shared.digest(path) for name, path in files.items()},
        "exit_status": 0,
    }
    if report["baseline_revision"] != BASELINE:
        raise ValueError("The compiled control does not use the frozen U4 revision")
    for name in ("legacy", "baseline", "direct"):
        report[name] = shared.compiled_observation(shared.output([files[name], "--measure"]))
    for name in ("direct_endpoints", "baseline_endpoints"):
        report[name] = json.loads(shared.output([files[name]]))
    report["oracle"] = shared.oracle_observation(shared.output(shared.COMMANDS["oracle"]))
    report["direct_over_baseline"] = comparison(report)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main(*sys.argv[1:])
