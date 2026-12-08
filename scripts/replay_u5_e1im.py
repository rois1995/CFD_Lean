"""Compare the E1I-M native controls, drivers, and checker cost on one runner."""

from contextlib import redirect_stdout
from fractions import Fraction
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import sys
from tempfile import TemporaryDirectory

import replay_e1_shared_interval_limiter as shared

BASELINE = "dc4dabeff4aebe1ffc4d631cb1feffcc0abcd548"
CONTROL = "benchmarks/E1DirectIntervalLimiterReplay.lean"
TARGET = "e1DirectIntervalLimiterReplay"
REGISTRATION = (
    f'\n[[lean_exe]]\nname = "{TARGET}"\nsrcDir = "benchmarks"\nroot = "E1DirectIntervalLimiterReplay"\n'
).encode()
BUILD = [*shared.BUILD, TARGET]


def comparison(report):
    """Check all paired controls and return the ratios against both predecessor entry points."""
    shared.require(report["candidate_controls"] == report["baseline_controls"],
                   "compiled signed traces or ordered rejections differ")
    shared.compare_observations(report["legacy_controls"], report["candidate_controls"], report["oracle"])
    cases = report["driver_cases"]
    shared.require(len(cases) == 25 and cases == report["baseline_driver_cases"],
                   "the 25 paired driver payloads differ")
    observations = report["cost"]
    expected = observations["candidate"]
    common = {key: value for key, value in expected.items() if key != "checker_ns"}
    shared.require((common["cells"], common["steps"], common["precision"], common["late_stage_failure"])
                   == (4096, 64, 80, True) and len(common["summaries"]) == 65,
                   "the paired cost fixture or late audit differs")
    for result in observations.values():
        shared.require(type(result["checker_ns"]) is int and result["checker_ns"] > 0
                       and {key: value for key, value in result.items() if key != "checker_ns"} == common,
                       "paired cost observations differ")
    return {name: shared.fraction(Fraction(expected["checker_ns"], observations[name]["checker_ns"]))
            for name in ("baseline_driver", "baseline_shared")}


def driver_cases(pinned, executable, revision):
    executable_digest = shared.digest(executable)
    with TemporaryDirectory() as temp:
        root = Path(temp)
        with redirect_stdout(sys.stderr):
            pinned.run_cases(executable, revision, root)
        cases = {}
        for case, _ in pinned.fixtures():
            payload = json.loads((root / (Path(case).stem + "-run") / "run.json").read_text())[pinned.KEY]
            shared.require(payload.pop("executable_sha256") == executable_digest,
                           f"driver executable provenance differs: {case}")
            claimed = payload.pop("claimed_build_revision")
            shared.require(claimed == revision, f"driver source provenance differs: {case}")
            cases[case] = payload
    return cases


def observe_cost(executable, flag):
    report = json.loads(shared.output([executable, flag]))
    words = report.pop("words")
    shared.require(len(words) == 64 and all(len(row) == 4096 for row in words),
                   "cost fixture did not capture all successor words")
    report["words_sha256"] = sha256(json.dumps(words, separators=(",", ":")).encode()).hexdigest()
    return report


def main(baseline_dir):
    baseline_dir = Path(baseline_dir)
    current = Path.cwd()
    pinned = shared.driver_support()
    files = {f"{label}_{key}": root / relative
             for label, root in (("candidate", current), ("baseline", baseline_dir))
             for key, relative in (("driver", shared.DRIVER), ("controls", shared.SHARED),
                                    ("measure", f".lake/build/bin/{TARGET}"))}
    revision = lambda root, ref: shared.output(["git", "-C", root, "rev-parse", ref])
    candidate = revision(current, "HEAD")
    shared.require(revision(baseline_dir, "HEAD") == BASELINE, "wrong frozen baseline")
    report = {
        "candidate": candidate,
        "tested_tree": revision(current, "HEAD^{tree}"),
        "baseline_revision": BASELINE,
        "baseline_tree": revision(baseline_dir, "HEAD^{tree}"),
        "lean": shared.output(["lean", "--version"]),
        "platform": f"{platform.system()} {platform.machine()}",
        "runner_image": os.environ.get("ImageVersion", ""),
        "fixture_sha256": shared.digest(CONTROL),
        "lake_manifest_sha256": shared.digest("lake-manifest.json"),
        "build_command": BUILD,
        "executable_sha256": {name: shared.digest(path) for name, path in files.items()}
                             | {"legacy_controls": shared.digest(shared.LEGACY)},
        "legacy_controls": shared.observe_native(shared.output([shared.LEGACY])),
        "candidate_controls": shared.observe_native(shared.output([files["candidate_controls"]])),
        "baseline_controls": shared.observe_native(shared.output([files["baseline_controls"]])),
        "oracle": shared.oracle_observation(pinned),
        "driver_cases": driver_cases(pinned, files["candidate_driver"], candidate),
        "baseline_driver_cases": driver_cases(pinned, files["baseline_driver"], BASELINE),
        "cost": {
            "baseline_driver": observe_cost(files["baseline_measure"], "--legacy"),
            "candidate": observe_cost(files["candidate_measure"], "--measure"),
            "baseline_shared": observe_cost(files["baseline_measure"], "--measure"),
        },
    }
    report["ratios"] = comparison(report)
    print(json.dumps(report, indent=2))
    if Fraction(report["ratios"]["baseline_driver"]) > Fraction(6, 5):
        raise SystemExit("direct checker exceeds 1.2x the production baseline")


if __name__ == "__main__":
    main(sys.argv[1])
