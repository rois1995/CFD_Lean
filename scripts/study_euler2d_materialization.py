"""Measure the indexed fv2d Euler loop with and without storing cell components."""

import argparse
import json
import os
from pathlib import Path
from statistics import median
import subprocess

DRIVER = Path("FV2Main.lean")
BENCHMARK = Path(".lake/build/bin/fv2d").resolve()


def instrument():
    source = DRIVER.read_text()
    edits = {
        "  let mut state := u\n  let mut faces": """  let materialize := (← IO.getEnv "CFDLEAN_STUDY_STORE") == some "1" && model == "euler"
  let words := (← IO.getEnv "CFDLEAN_STUDY_WORDS") == some "1"
  let start ← IO.monoNanosNow
  let mut state := u
  let mut faces""",
        "    state := next\n    faces": """    state := if materialize then
      let stored := next.map fun cell => Vector.ofFn (coordinates.unpack cell)
      stored.map fun cell => coordinates.pack cell.get
    else next
    if words then
      let bits := fun (cells : Array S) =>
        toJson (cells.map fun cell => (coords cell).map fun x => x.toBits.toNat)
      let record := Json.mkObj [("step", toJson (i + 1)), ("cells", bits state.toArray),
        ("interior", bits fs.toArray), ("boundary", bits bs.toArray)]
      let stdout ← IO.getStdout
      stdout.putStrLn s!"words {record.compress}"
      stdout.flush
    faces""",
        "  line \"after\" (coords (amount state))\n  if dump then":
            "  line \"after\" (coords (amount state))\n  IO.println s!\"time_ns {(← IO.monoNanosNow) - start}\"\n  if dump then",
    }
    for old, new in edits.items():
        if source.count(old) != 1:
            raise ValueError(f"Expected exactly one driver marker: {old}")
        source = source.replace(old, new)
    DRIVER.write_text(source)


def read_words(lines):
    return [json.loads(line.removeprefix("words ")) for line in lines if line.startswith("words ")]


def check_words(rows, mesh, steps):
    sizes = dict(cells=len(mesh["cells"]), interior=len(mesh["faces"]), boundary=len(mesh["boundaries"]))
    if len(rows) != steps:
        raise ValueError(f"Expected {steps} word records, got {len(rows)}")
    for step, row in enumerate(rows, 1):
        if row["step"] != step or any(
            len(row[key]) != size or any(
                len(cell) != 4 or any(type(word) is not int or not 0 <= word < 2**64 for word in cell)
                for cell in row[key])
            for key, size in sizes.items()):
            raise ValueError(f"Invalid Euler binary64 words at step {step}")


def run(case, store, words=False):
    env = os.environ | {"CFDLEAN_STUDY_STORE": str(int(store)), "CFDLEAN_STUDY_WORDS": str(int(words))}
    try:
        completed = subprocess.run([BENCHMARK, "--case", case, "--dump"], env=env, text=True,
                                   capture_output=True, timeout=30)
    except subprocess.TimeoutExpired as stopped:
        lines = (stopped.stdout or b"").decode().splitlines()
        return {"timeout": True, "words": read_words(lines)}
    if completed.returncode:
        raise RuntimeError(f"{case}: {completed.stderr.strip()}")
    lines = completed.stdout.splitlines()
    timings = [int(line.split()[1]) for line in lines if line.startswith("time_ns ")]
    if len(timings) != 1 or timings[0] <= 0:
        raise ValueError(f"{case}: invalid timing")
    return {"ns": timings[0], "words": read_words(lines),
            "outputs": [line for line in lines if not line.startswith(("words ", "time_ns "))]}


def measure(folder):
    for mesh in ("triangles", "patch"):
        original = json.loads(Path(f"cases/fixed-euler-{mesh}.json").read_text())
        for steps in (1, 2, 4):
            path = folder / f"{mesh}-{steps}.json"
            original["time"]["steps"] = steps
            path.write_text(json.dumps(original))
            reference, stored = (run(path, mode, words=True) for mode in (False, True))
            if stored.get("timeout") or (steps < 4 and reference.get("timeout")):
                raise RuntimeError(f"{path}: required word comparison could not finish")
            prefix = reference["words"]
            check_words(stored["words"], original["mesh"], steps)
            check_words(prefix, original["mesh"], len(prefix) if reference.get("timeout") else steps)
            if not prefix or prefix != stored["words"][:len(prefix)]:
                raise ValueError(f"{path}: different binary64 state or transfers")
            if not reference.get("timeout") and (len(prefix) != steps or reference["outputs"] != stored["outputs"]):
                raise ValueError(f"{path}: different complete output")
            measured = [run(path, mode) for mode in (False, True, True, False)]
            a, b = [measured[0], measured[3]], [measured[1], measured[2]]
            ratio = None if any(row.get("timeout") for row in a + b) else (
                median(row["ns"] for row in b) / median(row["ns"] for row in a))
            print(json.dumps({"mesh": mesh, "steps": steps, "checked_prefixes": len(prefix),
                              "baseline": a, "stored": b, "ratio": ratio,
                              "baseline_words": prefix, "stored_words": stored["words"]}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--instrument", action="store_true")
    parser.add_argument("--cases", type=Path)
    args = parser.parse_args()
    if args.instrument:
        instrument()
    else:
        measure(args.cases)
