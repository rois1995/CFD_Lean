"""Compare the compiled E1W-B checkers and archive the qualification evidence."""

import argparse
from fractions import Fraction
import hashlib
import importlib
import json
from math import inf, nextafter
import os
from pathlib import Path
import platform
import subprocess
import sys
import tarfile

LEGACY = ".lake/build/bin/e1WBReplay"
SHARED = ".lake/build/bin/e1SharedWBReplay"
ORACLE = "benchmarks/ReviewCases/e1w_b_burgers_oracle.py"
CONTROL = "benchmarks/ReviewCases/e1w_b_compiled_replay.py"
BUILD = ["lake", "build", "--wfail", "e1WBReplay", "e1SharedWBReplay"]
COMMANDS = {"legacy": [LEGACY, "{words}"], "shared": [SHARED, "{words}"],
            "words": ["python3", CONTROL, "--write-words", "{words}"],
            "oracle": ["python3", CONTROL, "--compare", "{legacy_log}"]}
ACCEPTED = {f"{fixture}-{method}" for fixture in ("sine", "square") for method in ("fe", "ssprk3")}
SHORT = {f"{fixture}-{method}" for fixture in ("short", "mixed") for method in ("fe", "ssprk3")}
REJECTED = {"rough-fe": ["rejected", "contraction-guard", "1", "0"],
            "cfl-cap-fe": ["rejected", "cfl-cap", "1", "0"]}
_CONTROL_BASE = [
    "errorBudget 1", "shape 0", "resourceLimit 0", "wordBinding 1", "nonfinite 1",
    "shape 1", "invalidParameters 1",
]
CONTROL_ERRORS = (_CONTROL_BASE + ["cflCap 1", "contractionGuard 1 (failsAtCenter) 1"]
                  + _CONTROL_BASE + ["coefficientWords 0", "cflCap 1",
                                     "contractionGuard 1 (failsAtCenter) 1", "wordBinding 1"]
                  + ["cflCap 1", "contractionGuard 1 (failsAtCenter) 1"])


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def row_digest(rows):
    out = hashlib.sha256()
    for row in rows:
        out.update((" ".join(map(str, row)) + "\n").encode())
    return out.hexdigest()


def support():
    path = str(Path(__file__).resolve().parents[1] / "benchmarks/ReviewCases")
    sys.path.insert(0, path)
    try:
        return importlib.import_module("e1w_b_compiled_replay"), importlib.import_module("e1w_b_burgers_oracle")
    finally:
        sys.path.remove(path)


def observe(log):
    gates, prefixes, words, errors, controls = {}, {}, {}, [], []
    for line in log.read_text().splitlines():
        label, *fields = line.split()
        match label, fields:
            case "gate", [case, *result, elapsed]:
                require(case not in gates, f"duplicate E1W-B gate: {case}")
                gates[case] = {"result": result, "checker_ns": int(elapsed)}
            case "prefix", [case, *prefix]:
                prefixes.setdefault(case, []).append(tuple(map(Fraction, prefix)))
            case "record", [case, *row]:
                words.setdefault(case, []).append(tuple(map(int, row)))
            case "control-rejection", reason:
                errors.append(" ".join(reason).replace("CFDLean.Exec.E1.Restart.Failure.", "")
                              .replace("CFDLean.Exec.E1.Restart.Diagnosis.", ""))
            case _:
                controls.append(line)
    return gates, prefixes, words, errors, controls


def observation(prefixes, words):
    return {"prefix_count": len(prefixes), "prefix_sha256": row_digest(prefixes),
            "record_count": len(words), "record_sha256": row_digest(words)}


def gate_fixtures(pinned):
    gate = json.loads(Path("specifications/E1W-B-results.json").read_text())["gate"]
    return {name: pinned.floats(f) for name, f in
            (gate["fixtures"] | {"rough": gate["negative_control"]}).items()}


def validate_results(report):
    legacy, shared, cases = (report[key] for key in ("legacy", "shared", "observations"))
    require(set(legacy) == set(shared) == ACCEPTED | REJECTED.keys()
            and set(cases) == ACCEPTED | REJECTED.keys() | SHORT, "E1W-B qualification inventory differs")
    for case in legacy:
        a, b = legacy[case], shared[case]
        require(a["result"] == b["result"] and all(
            isinstance(g["checker_ns"], int) and 0 < g["checker_ns"] < 60_000_000_000 for g in (a, b)),
            f"E1W-B paired result or time gate differs: {case}")
        if case in ACCEPTED:
            status, count, weighted, per_cell = a["result"]
            require((status, count) == ("accepted", "1000") and 0 <= Fraction(weighted) <= Fraction(1, 2**38)
                    and Fraction(per_cell) == Fraction(weighted) * 64, f"E1W-B weighted gate differs: {case}")
        else:
            require(a["result"] == REJECTED[case], f"E1W-B negative gate differs: {case}")
    require(report["control_rejections"] == CONTROL_ERRORS, "E1W-B checker rejection controls differ")


def check_oracle(report):
    validate_results(report)
    pinned, oracle = support()
    fixtures = gate_fixtures(pinned)
    for label, recorded in report["observations"].items():
        fixture, method = label.rsplit("-", 1)
        if fixture in fixtures:
            dx, dt, initial = fixtures[fixture]
            steps = [dt] * (1 if label in REJECTED else 1000)
        elif fixture == "cfl-cap":
            dx, dt, initial = fixtures["square"]
            steps = [nextafter(dt, inf)]
        elif fixture == "short":
            dx, steps, initial = 3., [0.25, 0.125], [1., 2., 0.]
        else:
            dx, steps, initial = 1., [0.5, 0.25], [1., 1., -1., -1.]
        records = oracle.trace(method, dx, initial, steps)
        prefixes = ([(weighted, weighted / Fraction(dx), defect) for weighted, defect in
                     oracle.certify(method, dx, initial, records, len(steps), oracle.BUDGET)]
                    if label not in REJECTED else [])
        require(recorded == observation(prefixes, pinned.record_words(records)),
                f"E1W-B archived words or prefixes differ from the frozen oracle: {label}")
        if label in ACCEPTED:
            require(list(map(Fraction, report["legacy"][label]["result"][2:])) == list(prefixes[-1][:2]),
                    f"E1W-B archived final bounds differ from the frozen oracle: {label}")


def main(root, candidate):
    files = ("words.txt", "prefixes.txt", "shared-prefixes.txt", "environment.txt", "results.txt")
    old, old_prefixes, old_words, old_errors, old_controls = observe(root / "prefixes.txt")
    shared, shared_prefixes, shared_words, errors, controls = observe(root / "shared-prefixes.txt")
    require(old_prefixes == shared_prefixes and old_words == shared_words, "E1W-B checker words or exact prefixes differ")
    require(not old_errors and old_controls == ["exact controls passed"]
            and controls == ["control-stage 2 radius-sensitive", "exact controls passed"],
            "E1W-B short controls did not finish")
    report = {
        "candidate": candidate,
        "tested_tree": subprocess.check_output(["git", "rev-parse", "HEAD^{tree}"], text=True).strip(),
        "lean": subprocess.check_output(["lean", "--version"], text=True).strip(),
        "platform": f"{platform.system()} {platform.machine()}",
        "runner": {"image": os.environ.get("ImageOS"), "version": os.environ.get("ImageVersion")},
        "build_command": BUILD, "commands": COMMANDS,
        "executable_sha256": {"legacy": digest(LEGACY), "shared": digest(SHARED)},
        "legacy": old, "shared": shared, "control_rejections": errors,
        "observations": {name: observation(old_prefixes.get(name, []), rows) for name, rows in old_words.items()},
    }
    validate_results(report)
    require((root / "results.txt").read_text().splitlines()[-1] ==
            "The 4,000 gate prefixes, short exact traces and native words match the frozen oracle.",
            "E1W-B frozen oracle comparison did not finish")
    with tarfile.open(root / "native-outputs.tar.gz", "w:gz") as archive:
        for name in files:
            archive.add(root / name, arcname=name)
    report["artifact_sha256"] = digest(root / "native-outputs.tar.gz")
    report["raw_sha256"] = {name: digest(root / name) for name in files}
    (root / "u3-e1w-b-native-replay.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("candidate")
    args = parser.parse_args()
    main(args.root, args.candidate)
