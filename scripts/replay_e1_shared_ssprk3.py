"""Replay inputs and native evidence for the frozen U3 E1S binding."""

from ast import literal_eval
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

LEGACY = ".lake/build/bin/e1SSPRK3Replay"
SHARED = ".lake/build/bin/e1SharedSSPRK3Replay"
DRIVER = ".lake/build/bin/fv1d"
ORACLE = "benchmarks/ReviewCases/e1s_ssprk3_oracle.py"
CASE = "cases/burgers-sine-e1s.json"
STAGES = ("first", "second", "blend", "third", "output")
BUILD = ["lake", "build", "--wfail", "e1SSPRK3Replay", "e1SharedSSPRK3Replay", "fv1d"]
COMMANDS = {
    "legacy": [LEGACY], "shared": [SHARED], "oracle": ["python3", ORACLE],
    "driver": [DRIVER, "--case", CASE, "--e1s-budget", "1/1000000000000",
               "--output", "{output_dir}", "--snapshot-every", "1"],
    "structured_replay": [SHARED, "{structured_input}"],
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def output(command):
    return subprocess.check_output(command, text=True).strip()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def fraction(value):
    b = Fraction(value)
    return f"{b.numerator}/{b.denominator}"


def word(value):
    return f"{int(value):016x}"


def normalize(data):
    return {
        "coefficient_words": list(map(word, data["coefficient_words"])),
        "timestep_words": list(map(word, data["timestep_words"])),
        "stage_words": [[list(map(word, stage)) for stage in step] for step in data["stage_words"]],
        "prefix_bounds": list(map(fraction, data["prefix_bounds"])),
        "per_cell_prefix_bounds": list(map(fraction, data["per_cell_prefix_bounds"])),
    }


def oracle_observation(stdout):
    pattern = (r"prefix=(\d+) dt_word=([0-9a-f]{16}) weighted_l1=\S+ "
               r"weighted_l1_bound=(\S+) stage_words=(.+)")
    steps, times, bounds = [], [], ["0/1"]
    for ix, line in enumerate(stdout.splitlines(), 1):
        match = re.fullmatch(pattern, line)
        require(match is not None and int(match[1]) == ix, "unexpected E1S oracle output")
        times.append(match[2])
        bounds.append(fraction(match[3]))
        steps.append([list(stage) for stage in literal_eval(match[4])])
    require(len(steps) == 2, "E1S oracle did not emit two steps")
    return {"timestep_words": times, "stage_words": steps, "prefix_bounds": bounds}


def structured_observation(candidate):
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        run_dir = tmp / "run"
        subprocess.run([arg.format(output_dir=run_dir) for arg in COMMANDS["driver"]],
                       env={**os.environ, "CFDLEAN_REVISION": candidate}, stdout=sys.stderr, check=True)
        record = json.loads((run_dir / "run.json").read_bytes())["trajectory_certification"]
        require(record["status"] == "accepted" and record["checker_result"] is True,
                "driver E1S record was not accepted")
        require(record["claimed_build_revision"] == candidate, "driver E1S revision mismatch")
        require(record["executable_sha256"] == digest(Path(DRIVER).read_bytes()), "driver E1S executable mismatch")
        require(record["budget_order"] == ["e1", "e2", "r2", "e3", "r3"], "driver E1S budget order mismatch")
        trace = record["trace"]
        require(record["steps"] == len(trace) == 2, "driver E1S step count mismatch")
        require(record["coefficient_words"] == record["expected_coefficient_words"], "driver E1S coefficient mismatch")
        request = {
            "dx": int(record["dx_word"]), "radius": int(record["box_radius_word"]),
            "initial": list(map(int, record["input_words"])),
            "coefficients": list(map(int, record["coefficient_words"])),
            "steps": [{"dt": int(step["dt_word"]),
                       "budgets": [Fraction(b).as_integer_ratio() for b in step["budgets"]]} for step in trace],
        }
        request_path = tmp / "structured-input.json"
        request_path.write_text(json.dumps(request))
        replay = normalize(json.loads(output([arg.format(structured_input=request_path)
                                              for arg in COMMANDS["structured_replay"]])))
        saved = normalize({
            "coefficient_words": record["coefficient_words"],
            "timestep_words": [step["dt_word"] for step in trace],
            "stage_words": [[step[key] for key in STAGES] for step in trace],
            "prefix_bounds": record["weighted_l1_prefix_bounds"],
            "per_cell_prefix_bounds": record["per_cell_prefix_bounds"],
        })
        require(replay == saved, "shared E1S replay differs from the structured driver record")
        return {
            "input": request, "driver": saved, "shared": replay,
            "input_words_sha256": record["input_words_sha256"],
            "trace_sha256": digest(json.dumps(trace, sort_keys=True, separators=(",", ":")).encode()),
        }


def main(candidate):
    subprocess.run(COMMANDS["legacy"], check=True, stdout=sys.stderr)
    raw = json.loads(output(COMMANDS["shared"]))
    shared = normalize(raw)
    oracle = oracle_observation(output(COMMANDS["oracle"]))
    require(oracle == {key: shared[key] for key in oracle}, "compiled E1S replay differs from the independent oracle")
    manifest = json.loads(Path("lake-manifest.json").read_text())
    print(json.dumps({
        "candidate": candidate,
        "tested_tree": output(["git", "rev-parse", "HEAD^{tree}"]),
        "lean": output(["lean", "--version"]),
        "platform": f"{platform.system()} {platform.machine()}",
        "mathlib_revision": next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"),
        "lake_manifest_sha256": digest(Path("lake-manifest.json").read_bytes()),
        "build_command": BUILD, "commands": COMMANDS,
        "executable_sha256": {label: digest(Path(COMMANDS[label][0]).read_bytes())
                              for label in ("legacy", "shared", "driver")},
        "exit_status": 0, "oracle": oracle, "shared": shared,
        "structured": structured_observation(candidate), "rejected_cases": raw["rejected_cases"],
    }, indent=2))


if __name__ == "__main__":
    main(sys.argv[1])
