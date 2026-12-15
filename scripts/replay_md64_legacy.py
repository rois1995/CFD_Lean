"""Compare the released native cases with the MD64 build using frozen case bytes."""

import argparse
from hashlib import file_digest
import json
import os
import re
from pathlib import Path
import subprocess
import tempfile

from replay_u1_native import git, replay_pair


RELEASE = "4d17caac6b913ad27d4f5ec26f5c707cde8551db"
AMENDMENT = "specifications/CONTRACTS-FV-MULTIDIMENSIONAL-native-pins.md"


def replay(baseline, candidate, revision, baseline_revision):
    env = os.environ | {"CFDLEAN_REVISION": RELEASE}
    amendment = Path(AMENDMENT).read_text()
    routes = dict(re.findall(r"^\| `([^ ]+\.json)` \| `(fv[12]d)` \|$", amendment, re.MULTILINE))
    weno = {case: (driver, digest) for case, driver, digest in re.findall(
        r"^\| `([^ ]+\.json)` \| `(fv[12]d)` \| `([a-f0-9]{64})` \|$", amendment, re.MULTILINE)}
    paths = [Path(p) for p in git("ls-tree", "-r", "--name-only", RELEASE, "--", "cases").decode().splitlines()]
    if len(routes) != 42 or set(routes) != {p.name for p in paths} or len(weno) != 4:
        raise ValueError("the reviewed legacy routing table differs from the release case inventory")
    pairs, digests = {}, {}
    for driver in ("fv1d", "fv2d"):
        pairs[driver] = (baseline / driver, candidate / driver)
        digests[driver] = []
        for binary in pairs[driver]:
            with binary.open("rb") as stream:
                digests[driver].append(file_digest(stream, "sha256").hexdigest())
    print(json.dumps({"baseline": baseline_revision, "candidate": revision, "driver_sha256_pairs": digests}), flush=True)
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        for path in paths:
            case = work / path.name
            case.write_bytes(git("show", f"{RELEASE}:{path}"))
            driver = routes[path.name]
            args = ["--case", case]
            if path.name == "burgers2d-shock-sheared-bj.json":
                args.extend(["--cells", "16"])
            replay_pair(pairs[driver], digests[driver], args, path.name, work, env)
        for file, (driver, digest) in weno.items():
            case = work / file
            doc = json.loads(case.read_bytes())
            doc["scheme"] = {"reconstruction": "weno-js5", "weno_epsilon": 2**-20}
            doc["time"] = {"integrator": "ssprk3", "policy": "fixed", "cfl": 1/64, "cfl_max": 1/2,
                           "final_time": 1/256}
            target = work / ("weno-" + file)
            target.write_text(json.dumps(doc) + "\n")
            with target.open("rb") as stream:
                if file_digest(stream, "sha256").hexdigest() != digest:
                    raise ValueError(f"{target.name}: WENO case differs from the reviewed bytes")
            replay_pair(pairs[driver], digests[driver], ["--case", target, "--cells", "8"], target.name, work, env)
        certificates = (
            ("e1-certificate", "burgers-sine-e1.json", ["--e1-budget", f"1/{10**12}"]),
            ("e1s-certificate", "burgers-sine-e1s.json", ["--e1s-budget", f"1/{10**12}"]),
            ("e1i-certificate", "burgers-sine-minmod-smoke.json",
             ["--e1i-budget", f"1/{2**44}", "--e1i-width", f"1/{2**56}"]),
            ("euler-p80-certificate", "euler-density-wave.json",
             ["--e1e-budget", f"1/{2**38}", "--e1e-width", f"1/{2**48}"]),
        )
        for label, file, flags in certificates:
            replay_pair(pairs["fv1d"], digests["fv1d"], ["--case", work / file, *flags], label,
                        work, env, certified=True)

        graded = json.loads((work / "euler-density-wave.json").read_bytes())
        graded["mesh"] = {"cells": 8, "grading": {"kind": "geometric", "ratio": 1.05}}
        graded["time"] = {"integrator": "ssprk3", "policy": "fixed", "cfl": 1/64, "cfl_max": 1/2,
                          "final_time": 1/256}
        graded_path = work / "graded-euler.json"
        graded_path.write_text(json.dumps(graded) + "\n")
        replay_pair(pairs["fv1d"], digests["fv1d"], ["--case", graded_path], "graded-euler", work, env)
        for driver, file in (("fv1d", "graded-euler.json"), ("fv2d", "burgers2d-sine-sheared-muscl.json"),
                             ("fv2d", "hll-burgers-indexed-triangles.json")):
            trace = work / (file + ".trace")
            control = subprocess.run([candidate / driver, "--case", work / file, "--md64-trace", trace],
                                     env=env, capture_output=True, timeout=60, check=False)
            if control.returncode != 1 or b"md64: unsupported-route" not in control.stderr or trace.exists():
                raise ValueError(f"{file}: expected unsupported MD64 geometry, got {control.stderr!r}")
            print(json.dumps({"case": file, "md64_status": "unsupported-route", "exit": control.returncode}),
                  flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("candidate_revision")
    parser.add_argument("baseline_revision")
    args = parser.parse_args()
    replay(args.baseline.resolve(), args.candidate.resolve(), args.candidate_revision, args.baseline_revision)
