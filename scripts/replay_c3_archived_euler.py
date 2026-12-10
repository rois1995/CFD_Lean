"""Replay the frozen Euler corpus through the archived pair and the live checker."""

import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from replay_e1_shared_euler_interval import digest, normalized_result, require


ROOT = Path(__file__).resolve().parents[1]
MAP = ROOT / "specifications/CONTRACTS-C3-E1E-archival-results.json"
CONTROLS = "benchmarks/ReviewCases/c3_euler_archive_controls.json"
CORPUS = "evidence/E1/u4-helpers-e1e-native-replay.json"
REPLAY = ".lake/build/bin/e1SharedEulerIntervalReplay"


def compare(archive):
    bindings = json.loads(MAP.read_bytes())
    for path, expected in bindings["corpus"].items():
        source = ROOT if path == CONTROLS else archive
        require(digest(source / path) == expected, f"C3 Euler corpus digest differs: {path}")

    frozen = json.loads((archive / CORPUS).read_bytes())
    cases = {
        f"native/{name}": row for name, row in frozen["shared"]["traces"].items()
    } | {
        f"driver/{name}": row for name, row in frozen["driver_cases"].items() if "trace" in row
    }
    for row in json.loads((ROOT / CONTROLS).read_bytes()):
        name = f"control/{row['name']}"
        require(name not in cases, f"Duplicate C3 Euler case: {name}")
        cases[name] = {"trace": row["trace"], "result": row["expected"]}

    old, live = archive / REPLAY, ROOT / REPLAY
    results = {}
    with TemporaryDirectory() as work:
        request = Path(work) / "trace.json"
        for name, row in cases.items():
            request.write_text(json.dumps(row["trace"]), encoding="utf-8")
            archived = json.loads(subprocess.check_output([old, request]))
            current = json.loads(subprocess.check_output([live, request]))
            require(archived == current
                    and normalized_result(archived) == normalized_result(row["result"]),
                    f"Archived and live Euler verdicts differ: {name}")
            results[name] = current
    return {"archive_executable_sha256": digest(old), "live_executable_sha256": digest(live),
            "verdicts": results}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    print(json.dumps(compare(parser.parse_args().archive.resolve()), indent=2))
