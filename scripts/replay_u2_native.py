"""Replay the frozen U2 fv2d cases against the matching candidate on one runner."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import tempfile

from replay_u1_native import ROOT, center_field, git, replay_pair, write_case


BASELINE = "c376a0b3f3aefc415a21c23bd97d29cb7f965001"
CASES = (
    "advection2d-sine-cosine.json",
    "advection2d-sine-cosine-fe.json",
    "advection2d-sine-cosine-muscl.json",
    "advection2d-sine-cosine-bj.json",
    "advection2d-sine-cosine-sheared.json",
    "advection2d-sine-cosine-sheared-fe.json",
    "advection2d-sine-cosine-sheared-muscl.json",
    "advection2d-sine-cosine-sheared-bj.json",
    "burgers2d-sine.json",
    "burgers2d-sine-muscl.json",
    "burgers2d-sine-bj.json",
    "burgers2d-sine-sheared.json",
    "burgers2d-sine-sheared-muscl.json",
    "burgers2d-sine-sheared-bj.json",
    "burgers2d-shock-sheared-bj.json",
    "fixed-scalar-patch.json",
    "fixed-scalar-triangles.json",
    "fixed-euler-patch.json",
    "fixed-euler-triangles.json",
)


def replay(baseline, candidate, revision):
    env = os.environ | {"CFDLEAN_REVISION": BASELINE}
    binaries = (baseline, candidate)
    digests = tuple(hashlib.sha256(path.read_bytes()).hexdigest() for path in binaries)
    print(json.dumps({"baseline": BASELINE, "candidate": revision, "cwd": str(ROOT),
                      "runner": env.get("RUNNER_OS"), "architecture": env.get("RUNNER_ARCH"),
                      "executable": "fv2d", "baseline_sha256": digests[0],
                      "candidate_sha256": digests[1]}), flush=True)
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        for name in CASES:
            case = work / name
            case.write_bytes(git("show", f"{BASELINE}:cases/{name}"))
            args = ["--case", case]
            if name == "burgers2d-shock-sheared-bj.json":
                args.extend(("--cells", "16"))
            replay_pair(binaries, digests, args, name, work, env)
        stop = json.loads((work / "burgers2d-sine-sheared-muscl.json").read_bytes())
        stop["mesh"]["cells"] = 3
        stop["initial_condition"] = {"sampling": {"kind": "center"},
                                     "u": center_field([[1, -3, -4], [-4, -1, -2], [-3, 3, -1]])}
        stop["time"] = {"integrator": "ssprk3", "cfl": 1, "cfl_max": 1, "steps": 1}
        failure = work / "burgers2d-stage-stop.json"
        write_case(failure, stop)
        partial = replay_pair(binaries, digests, ["--case", failure], failure.stem, work, env,
                              exit_status=2, cfl_stop=(1, 2))
        if not partial or "run.json" in partial:
            raise ValueError(f"{failure.stem}: expected partial snapshots without a completion manifest")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("candidate_revision")
    args = parser.parse_args()
    replay(args.baseline.resolve(), args.candidate.resolve(), args.candidate_revision)
