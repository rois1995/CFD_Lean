"""Archive native and independent E1I-B observations in a common representation."""

from ast import literal_eval
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import platform
import re
import subprocess
import sys

LEGACY = ".lake/build/bin/e1IntervalReplay"
SHARED = ".lake/build/bin/e1SharedIntervalReplay"
ORACLE = "benchmarks/ReviewCases/e1i_burgers_oracle.py"
BUILD = ["lake", "build", "--wfail", "e1IntervalReplay", "e1SharedIntervalReplay"]
COMMANDS = {"legacy": [LEGACY, "--measure"], "shared": [SHARED, "--measure"], "oracle": ["python3", ORACLE]}
ARCHIVE_REVISION = "64f0644ba243ec9686742d74b3de5110d697d9de"
ARCHIVE_TREE = "f851f9fe2e273416a7479d3b8392de661c73c086"
LIVE_BUILD = ["lake", "build", "--wfail", "e1SharedIntervalReplay"]
ARCHIVE_BUILD = ["lake", "build", "--wfail", "e1IntervalReplay"]
FRACTIONS = ("width", "interval_cell", "interval_L1", "comparison_L1", "comparison_cell")
COST_FRACTIONS = ("first_width", "max_width", "max_bound")
METHODS = {"forwardEuler": "FE", "ssprk3": "SSPRK3"}


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def output(command):
    return subprocess.check_output(command, text=True).strip()


def fraction(value):
    q = Fraction(value)
    return f"{q.numerator}/{q.denominator}"


def compiled_observation(text):
    report = {"short": [], "plateau": {}, "cost": [], "rejections": [], "absorbing_errors": False}
    for line in text.splitlines():
        label, *fields = line.split()
        if label == "rejection":
            row = dict(field.split("=", 1) for field in fields)
            report["rejections"].append([row["reason"].rsplit(".", 1)[-1], int(row["step"])])
            continue
        if line == "absorbing arithmetic errors preserved":
            report["absorbing_errors"] = True
            continue
        method = METHODS[label.rsplit(".", 1)[-1]]
        if fields[0] == "plateau":
            report["plateau"][method] = fraction(fields[1].removeprefix("max_width="))
            continue
        row = dict(field.split("=", 1) for field in fields)
        if "prefix" in row:
            observed = {"method": method, "prefix": int(row["prefix"]),
                        **{key: fraction(row[key]) for key in FRACTIONS}}
            if "words" in row:
                observed["words"] = [f"{word:016x}" for word in json.loads(row["words"])]
            report["short"].append(observed)
        elif row["status"] == "accepted":
            report["cost"].append({
                "method": method,
                **{key: int(row[key]) for key in ("N", "steps", "p", "checker_ns")},
                **{key: fraction(row[key]) for key in COST_FRACTIONS},
            })
        else:
            raise ValueError(f"unrecognized compiled interval line: {line}")
    return report


def oracle_observation(text):
    short, plateau = [], {}
    for line in text.splitlines():
        prefix = re.fullmatch(r"(FE|SSPRK3) prefix=(\d+) words=(.+?) width=(\S+)"
                              r" interval_cell=(\S+) interval_L1=(\S+)"
                              r" E1[PS]_L1=(\S+) E1[PS]_cell=(\S+)", line)
        if prefix:
            method, k, words, *bounds = prefix.groups()
            short.append({"method": method, "prefix": int(k), "words": list(literal_eval(words)),
                          **{k: fraction(v) for k, v in zip(FRACTIONS, bounds, strict=True)}})
        accepted_plateau = re.fullmatch(r"(FE|SSPRK3) plateau accepted at p=80 for 3 steps; max_width=(\S+)", line)
        if accepted_plateau:
            plateau[accepted_plateau[1]] = fraction(accepted_plateau[2])
    return {"short": short, "plateau": plateau}


def without(rows, field):
    return [{key: value for key, value in row.items() if key != field} for row in rows]


def compare_observations(legacy, shared, oracle):
    if (shared["short"] != oracle["short"] or without(shared["short"], "words") != legacy["short"]
            or len(shared["short"]) != 5):
        raise ValueError("compiled short interval traces differ from the independent oracle or legacy replay")
    if shared["plateau"] != oracle["plateau"] or shared["plateau"] != legacy["plateau"] or len(shared["plateau"]) != 2:
        raise ValueError("compiled plateau widths differ")
    if (without(shared["cost"], "checker_ns") != without(legacy["cost"], "checker_ns")
            or len(shared["cost"]) != 12):
        raise ValueError("compiled cost-trace observations differ")


def archive_source(archive):
    archive = Path(archive).resolve()
    revision = output(["git", "-C", archive, "rev-parse", "HEAD"])
    tree = output(["git", "-C", archive, "rev-parse", "HEAD^{tree}"])
    modified = output(["git", "-C", archive, "status", "--porcelain", "--untracked-files=no"])
    if (revision, tree) != (ARCHIVE_REVISION, ARCHIVE_TREE) or modified:
        raise ValueError("The historical interval replay must use the clean pinned checkout")
    for path in ("lean-toolchain", "lake-manifest.json"):
        if digest(archive / path) != digest(path):
            raise ValueError(f"Different dependency inputs for historical interval replay: {path}")
    return archive / LEGACY


def main(candidate, archive):
    legacy_exe = archive_source(archive)
    legacy = compiled_observation(output([legacy_exe, "--measure"]))
    shared = compiled_observation(output(COMMANDS["shared"]))
    oracle = oracle_observation(output(COMMANDS["oracle"]))
    compare_observations(legacy, shared, oracle)
    qualification = Path("evidence/E1/u3-shared-interval-burgers-native-replay.json")
    if qualification.read_bytes() != (Path(archive) / qualification).read_bytes():
        raise ValueError("The accepted interval replay differs from the pinned archive")
    frozen = json.loads(qualification.read_bytes())
    for name, result in (("legacy", legacy), ("shared", shared)):
        expected = frozen[name]
        stable = result | {"cost": without(result["cost"], "checker_ns")}
        if stable != expected | {"cost": without(expected["cost"], "checker_ns")}:
            raise ValueError(f"{name} interval controls differ from the accepted replay")
    manifest = json.loads(Path("lake-manifest.json").read_text())
    print(json.dumps({
        "candidate": candidate,
        "tested_tree": output(["git", "rev-parse", "HEAD^{tree}"]),
        "archive_revision": ARCHIVE_REVISION,
        "archive_tree": ARCHIVE_TREE,
        "lean": output(["lean", "--version"]),
        "platform": f"{platform.system()} {platform.machine()}",
        "mathlib_revision": next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"),
        "lake_manifest_sha256": digest("lake-manifest.json"),
        "build_commands": {"candidate": LIVE_BUILD, "archive": ARCHIVE_BUILD},
        "commands": COMMANDS | {"legacy": [str(legacy_exe), "--measure"]},
        "executable_sha256": {"legacy": digest(legacy_exe), "shared": digest(SHARED)},
        "exit_status": 0, "oracle": oracle, "legacy": legacy, "shared": shared,
    }, indent=2))


if __name__ == "__main__":
    main(*sys.argv[1:])
