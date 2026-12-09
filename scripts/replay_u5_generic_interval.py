"""Compare the generic U5 fixture and rerun the accepted direct interval controls."""

import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys

import replay_e1_shared_interval as ib
import replay_e1_shared_interval_limiter as im
from replay_u5_e1ib import DIRECT
from replay_u5_e1im import TARGET

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmarks/ReviewCases"))
from u5_generic_interval_oracle import observations

FIXTURE = "benchmarks/E1GenericIntervalQualification.lean"
ORACLE = "benchmarks/ReviewCases/u5_generic_interval_oracle.py"
EXECUTABLES = {"e1ib": ib.SHARED, "e1ib_endpoints": DIRECT,
               "e1im": im.SHARED, "e1im_late_stage": f".lake/build/bin/{TARGET}"}
ACCEPTED_B = "evidence/E1/u5-e1i-b-paired-replay.json"
ACCEPTED_M = "evidence/E1/u5-e1i-m-paired-replay.json"


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def check_observations(fixture, regression):
    if fixture != observations():
        raise ValueError("The generic interval layers or labelled slots differ from the rational oracle")
    b = json.loads(Path(ACCEPTED_B).read_bytes())
    m = json.loads(Path(ACCEPTED_M).read_bytes())
    current_b = regression["e1ib"]
    current_m = regression["e1im"]
    expected_b = {**b["direct"], "cost": []}
    if (current_b != expected_b
            or current_b["short"] != b["oracle"]["short"]
            or current_b["plateau"] != b["oracle"]["plateau"]
            or regression["e1ib_endpoints"] != b["direct_endpoints"]):
        raise ValueError("The E1I-B native or ordered rejection observations differ")
    if (current_m != m["candidate_controls"] or current_m["traces"] != m["oracle"]
            or regression["e1im_late_stage"] != "second FE audit rejected the plateau"):
        raise ValueError("The E1I-M native or ordered rejection observations differ")


def main():
    native = {case: subprocess.check_output([target], text=True, timeout=180).strip()
              for case, target in EXECUTABLES.items()}
    fixture = json.loads(subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", FIXTURE], timeout=180))
    regression = {
        "e1ib": ib.compiled_observation(native["e1ib"]),
        "e1ib_endpoints": json.loads(native["e1ib_endpoints"]),
        "e1im": im.observe_native(native["e1im"]),
        "e1im_late_stage": native["e1im_late_stage"],
    }
    check_observations(fixture, regression)
    print(json.dumps({
        "source_sha": ib.output(["git", "rev-parse", "HEAD"]),
        "source_tree": ib.output(["git", "rev-parse", "HEAD^{tree}"]),
        "toolchain_sha256": digest("lean-toolchain"),
        "fixture_sha256": digest(FIXTURE),
        "oracle_sha256": digest(ORACLE),
        "executable_sha256": {name: digest(path) for name, path in EXECUTABLES.items()},
        "runner": {"platform": platform.platform(), "architecture": platform.machine(),
                   "image": os.environ.get("ImageVersion", "local")},
        "fixture": fixture,
        "regression": regression,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
