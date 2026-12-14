"""Compare live E1M verdicts with the immutable native replay and rational oracle."""

import json
from pathlib import Path
import subprocess
import sys

from replay_e1_shared_limiter import LEGACY, SHARED, compare_oracle, digest, oracle_observation


def observations(root):
    report = json.loads(subprocess.check_output([SHARED], cwd=root))
    for cases in report.values():
        for case in cases.values():
            case["words"] = [f"{word:016x}" for word in case["words"]]
    return report


def functional(report):
    return {group: {limiter: {key: value for key, value in case.items()
                            if key not in {"legacy_checker_ns", "shared_checker_ns"}}
                    for limiter, case in cases.items()}
            for group, cases in report.items()}


def provenance(root, executables):
    revision, tree = subprocess.check_output(
        ["git", "rev-parse", "HEAD", "HEAD^{tree}"], cwd=root, text=True).splitlines()
    return {"revision": revision, "tree": tree,
            "executable_sha256": {name: digest(root / path) for name, path in executables.items()}}


def replay(archive, record, candidate):
    preserved = json.loads(Path(record["qualification"]).read_bytes())
    signed = record["qualification_provenance"]
    if any(preserved[key] != value for key, value in signed.items()):
        raise ValueError("The accepted limiter evidence differs from its original qualification")
    original = subprocess.check_output([LEGACY], cwd=archive, text=True).splitlines()
    if original[-1:] != ["E1M replay passed all exact cells, output words, branch flips and checker decisions"]:
        raise ValueError("The archived standalone checker did not pass its fixed controls")
    historical = observations(archive)
    live = observations(Path.cwd())
    oracle = oracle_observation()
    compare_oracle(live, oracle)
    if functional(live) != functional(historical) or functional(live) != functional(preserved["shared"]):
        raise ValueError("The live limiter words, exact cells or verdicts differ from the accepted replay")
    if oracle != preserved["oracle"]:
        raise ValueError("The independent limiter oracle differs from the accepted observation")
    baseline = provenance(archive, {"legacy": LEGACY, "shared": SHARED})
    if (baseline["revision"], baseline["tree"]) != (record["archive"]["revision"], record["archive"]["tree"]):
        raise ValueError("The rebuilt limiter archive differs from its source pin")
    live_build = provenance(Path.cwd(), {"shared": SHARED})
    reviewed_tree = subprocess.check_output(["git", "rev-parse", f"{candidate}^{{tree}}"], text=True).strip()
    if live_build["tree"] != reviewed_tree:
        raise ValueError("The compiled live limiter tree differs from the candidate")
    return {"archive": baseline, "candidate": candidate, "live": live_build,
            "accepted_qualification": signed, "standalone_archive": original,
            "archived_observations": historical, "live_observations": live, "oracle": oracle}


if __name__ == "__main__":
    print(json.dumps(replay(Path(sys.argv[1]), json.loads(Path(sys.argv[2]).read_bytes()), sys.argv[3]), indent=2))
