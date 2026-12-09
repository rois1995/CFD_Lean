"""Compare the shared 1D store with the previously materialized driver and checker."""

import argparse
import json
from pathlib import Path
from statistics import median
import subprocess

from replay_e1e_cost import CASES, sample


def instrument(path):
    source = path.read_text()
    edits = {
        "  let result ← evolve physics options plan h initial":
            "  let start ← IO.monoNanosNow\n  let result ← evolve physics options plan h initial",
        "  let (steps, time, final, summary) ← match result with":
            "  let elapsed := (← IO.monoNanosNow) - start\n"
            "  let (steps, time, final, summary) ← match result with",
        "  let exact ← match reference time with":
            '  IO.println s!"materialization_ns {elapsed}"\n'
            '  IO.println (toJson ((rows final).map (fun r => r.map (fun x => x.toBits.toNat)))).compress\n'
            '  let exact ← match reference time with',
    }
    for old, new in edits.items():
        if source.count(old) != 1:
            raise ValueError(f"{path}: expected exactly one marker {old!r}")
        source = source.replace(old, new)
    path.write_text(source)


def driver(binary, fixture):
    result = subprocess.run([binary, "--case", fixture, "--dump"], text=True,
                            capture_output=True, check=True, timeout=60)
    lines = result.stdout.splitlines()
    durations = [int(line.split()[1]) for line in lines if line.startswith("materialization_ns ")]
    if len(durations) != 1 or durations[0] <= 0:
        raise ValueError(f"{fixture}: invalid native timing")
    return durations[0], ([line for line in lines if not line.startswith("materialization_ns ")], result.stderr)


def compare(label, baseline, candidate, repetitions):
    reference, wanted = baseline(), candidate()
    if reference[1] != wanted[1]:
        raise ValueError(f"{label}: different outcomes")

    def batch(run):
        samples = [run() for _ in range(repetitions)]
        if any(outcome != reference[1] for _, outcome in samples):
            raise ValueError(f"{label}: timing run differs from the accepted result")
        return sum(ns for ns, _ in samples)

    old, new = [], []
    for i in range(6):
        first, second = (baseline, candidate) if i % 2 == 0 else (candidate, baseline)
        a, b = batch(first), batch(second)
        old.append(a if i % 2 == 0 else b)
        new.append(b if i % 2 == 0 else a)
    ratio = median(new) / median(old)
    passed = 20 * median(new) <= 21 * median(old)
    print(json.dumps(dict(case=label, repetitions=repetitions, baseline_ns=old, candidate_ns=new,
                          ratio=ratio, gate=1.05, passes=passed, outcome=reference[1])), flush=True)
    return passed


def qualify(baseline, candidate, folder):
    passes = []
    driver_cases = (
        "euler-density-wave", "euler-density-wave-vanleer", "euler-periodic-shock-tube",
        "euler-density-wave-graded", "burgers-sine-minmod", "advection-sine",
    )
    graded = json.loads(Path("cases/euler-density-wave.json").read_text())
    graded["mesh"]["grading"] = dict(kind="geometric", ratio=1.25)
    (folder / "euler-density-wave-graded.json").write_text(json.dumps(graded, indent=2) + "\n")
    for label in driver_cases:
        fixture = (folder if label.endswith("-graded") else Path("cases")) / f"{label}.json"
        passes.append(compare(label, lambda: driver(baseline / "fv1d", fixture),
                              lambda: driver(candidate / "fv1d", fixture), 8))

    archive = Path("evidence/E1/u4-helpers-e1e-native-replay.json")
    traces = json.loads(archive.read_text())["shared"]["traces"]
    for label in CASES:
        expected = traces[label]["result"]

        def checker(root):
            return sample(root / "u4EulerCost", "--whole-shared", archive, label, expected), expected

        passes.append(compare(label, lambda: checker(baseline), lambda: checker(candidate), 1))
    if not all(passes):
        raise SystemExit("A native 1D row exceeds the 1.05× gate")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_subparsers(dest="command", required=True)
    patch = mode.add_parser("instrument")
    patch.add_argument("paths", type=Path, nargs="+")
    measure = mode.add_parser("measure")
    measure.add_argument("baseline", type=Path)
    measure.add_argument("candidate", type=Path)
    measure.add_argument("folder", type=Path)
    args = parser.parse_args()
    if args.command == "instrument":
        for path in args.paths:
            instrument(path)
    else:
        qualify(args.baseline, args.candidate, args.folder)
