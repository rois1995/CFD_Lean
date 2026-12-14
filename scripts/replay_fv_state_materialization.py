"""Qualify the indexed 2D production binding on a hosted runner."""

import argparse
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import sys

from study_euler2d_materialization import check_words, read_words

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmarks/ReviewCases"))
from euler2d_binary64_oracle import replay


def instrument(path):
    source = path.read_text()
    edits = {
        "  let mut state := u\n  let mut faces": """  let words := (← IO.getEnv "CFDLEAN_STUDY_WORDS") == some "1"
  let start ← IO.monoNanosNow
  let mut state := u
  let mut faces""",
        "    state := next\n    faces": """    state := next
    if words then
      let bits := fun (cells : Array S) =>
        toJson (cells.map fun cell => (coords cell).map fun x => x.toBits.toNat)
      let record := Json.mkObj [("step", toJson (i + 1)), ("cells", bits state.toArray),
        ("interior", bits fs.toArray), ("boundary", bits bs.toArray)]
      IO.println s!"words {record.compress}"
    faces""",
        '  line "after" (coords (amount state))\n  if dump then':
            '  line "after" (coords (amount state))\n  IO.println s!"time_ns {(← IO.monoNanosNow) - start}"\n  if dump then',
    }
    for old, new in edits.items():
        if source.count(old) != 1:
            raise ValueError(f"{path}: expected exactly one marker {old!r}")
        source = source.replace(old, new)
    path.write_text(source)


def run(binary, case, words=False):
    env = os.environ | {"CFDLEAN_STUDY_WORDS": str(int(words))}
    lines = subprocess.check_output([binary, "--case", case, "--dump"], env=env,
                                    timeout=30, text=True).splitlines()
    ns, = [int(line.split()[1]) for line in lines if line.startswith("time_ns ")]
    if ns <= 0:
        raise ValueError(f"{case}: invalid clock sample")
    return ns, read_words(lines), [line for line in lines if not line.startswith(("words ", "time_ns "))]


def qualify(baseline, candidate, folder):
    passes = []
    slowdown_limit = 1.5
    for model, mesh, steps, gate, repetitions in (
        ("euler", "triangles", 1, slowdown_limit, 8),
        ("euler", "triangles", 2, 0.80, 1),
        ("euler", "patch", 1, slowdown_limit, 8),
        ("euler", "patch", 2, 0.80, 1),
        ("euler", "grid16", 2, slowdown_limit, 1),
        ("scalar", "triangles", 1, slowdown_limit, 32),
        ("scalar", "patch", 1, slowdown_limit, 32),
        ("euler", "triangles", 4, None, 1),
        ("euler", "patch", 4, None, 1),
        ("euler", "grid16", 4, None, 1),
    ):
        fixture = "fixed-euler-grid16" if mesh == "grid16" else f"fixed-{model}-{mesh}"
        case = json.loads(Path(f"cases/{fixture}.json").read_text())
        case["time"]["steps"] = steps
        path = folder / f"{fixture}-{steps}.json"
        path.write_text(json.dumps(case, indent=2) + "\n")

        _, observed, output = run(candidate, path, words=model == "euler")
        if model == "euler":
            check_words(observed, case["mesh"], steps)
            if observed != replay(case):
                raise ValueError(f"{path}: candidate differs from the independent binary64 oracle")
        if gate is None:
            elapsed, _, _ = run(candidate, path)
            print(json.dumps(dict(case=path.name, candidate_ns=[elapsed], words=observed)), flush=True)
            continue

        _, prior, reference_output = run(baseline, path, words=model == "euler")
        if model == "euler":
            check_words(prior, case["mesh"], steps)
        if prior != observed or reference_output != output:
            raise ValueError(f"{path}: baseline and candidate results differ")

        old, new = [], []
        if model == "scalar":
            # Pair short samples at the invocation level so that a scalar timing
            # block cannot put all baseline runs before a runner load change.
            for i in range(12):
                old_total, new_total = 0, 0
                for j in range(repetitions):
                    if (i + j) % 2:
                        new_total += run(candidate, path)[0]
                        old_total += run(baseline, path)[0]
                    else:
                        old_total += run(baseline, path)[0]
                        new_total += run(candidate, path)[0]
                old.append(old_total)
                new.append(new_total)
        else:
            def batch(binary):
                return sum(run(binary, path)[0] for _ in range(repetitions))

            for i in range(6):
                if i % 2:
                    new.append(batch(candidate))
                    old.append(batch(baseline))
                else:
                    old.append(batch(baseline))
                    new.append(batch(candidate))
        ratio = median(new) / median(old)
        passes.append(ratio <= gate)
        print(json.dumps(dict(case=path.name, repetitions=repetitions, baseline_ns=old, candidate_ns=new,
                              ratio=ratio, gate=gate, words=observed, passes=passes[-1])), flush=True)
    if not all(passes):
        raise SystemExit("Indexed FV materialization exceeded a native threshold")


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
