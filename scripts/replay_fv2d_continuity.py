"""Compare complete fv2d advection and indexed-fixture output against the pre-Burgers binary."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]


def files(directory):
    return {str(p.relative_to(directory)): p.read_bytes() for p in directory.rglob("*") if p.is_file()}


def replay(baseline, candidate, revision):
    env = os.environ | {"CFDLEAN_REVISION": revision}
    cases = sorted((ROOT / "cases").glob("advection2d-*.json"))
    cases += sorted((ROOT / "cases").glob("fixed-*.json"))
    if len(cases) != 12:
        raise ValueError(f"Expected eight advection and four fixture cases, got {len(cases)}")
    with tempfile.TemporaryDirectory() as temp:
        for case in cases:
            out = Path(temp) / "output"
            args = ["--case", str(case), "--dump", "--snapshot-every", "1", "--output", str(out)]
            ref = subprocess.run([baseline, *args], check=True, capture_output=True, env=env)
            out.rename(Path(temp) / "baseline")
            actual = subprocess.run([candidate, *args], check=True, capture_output=True, env=env)
            if (ref.stdout, ref.stderr) != (actual.stdout, actual.stderr):
                raise ValueError(f"{case.name}: console output differs")
            expected_files = files(Path(temp) / "baseline")
            actual_files = files(out)
            if expected_files != actual_files:
                mismatch = sorted(k for k in expected_files.keys() | actual_files.keys()
                                  if expected_files.get(k) != actual_files.get(k))
                raise ValueError(f"{case.name}: saved output differs: {mismatch}")
            print(f"{case.name}: {len(actual_files)} saved files and console output match")
            for directory in (Path(temp) / "baseline", out):
                for path in sorted(directory.rglob("*"), reverse=True):
                    path.unlink() if path.is_file() else path.rmdir()
                directory.rmdir()
    for binary in (baseline, candidate):
        print(f"{binary.name}: {hashlib.sha256(binary.read_bytes()).hexdigest()}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("revision")
    args = parser.parse_args()
    replay(args.baseline.resolve(), args.candidate.resolve(), args.revision)
