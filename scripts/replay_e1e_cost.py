"""Measure the frozen E1E checker and compiled shared candidate in paired order."""

import argparse
import json
from pathlib import Path
from statistics import median
import subprocess

CASES = (
    "wave-fe-16-8", "wave-fe-64-16", "wave-fe-16-24",
    "wave-ssprk3-16-8", "wave-ssprk3-64-16", "wave-ssprk3-16-24",
)


def sample(binary, switch, archive, label, expected):
    output = subprocess.check_output([binary, switch, archive, label], text=True)
    row = json.loads(output)
    if row["case"] != label or row["result"] != expected or type(row["ns"]) is not int or row["ns"] <= 0:
        raise ValueError(f"{label}: invalid checker outcome or timing from {binary}")
    return row["ns"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    traces = json.loads(args.archive.read_text())["shared"]["traces"]
    report = []
    for label in CASES:
        expected = traces[label]["result"]
        baseline = (args.baseline, "--whole-legacy", args.archive, label, expected)
        candidate = (args.candidate, "--whole-shared", args.archive, label, expected)
        first_baseline, first_candidate = sample(*baseline), sample(*candidate)
        second_candidate, second_baseline = sample(*candidate), sample(*baseline)
        baseline_ns = [first_baseline, second_baseline]
        candidate_ns = [first_candidate, second_candidate]
        b, c = map(median, (baseline_ns, candidate_ns))
        report.append({
            "case": label, "result": expected, "baseline_ns": baseline_ns, "candidate_ns": candidate_ns,
            "ratio": c / b, "passes": 5 * sum(candidate_ns) <= 6 * sum(baseline_ns),
        })
    print(json.dumps(report, indent=2))
    if not all(row["passes"] for row in report):
        raise SystemExit("E1E candidate exceeds the 1.2× threshold")


if __name__ == "__main__":
    main()
