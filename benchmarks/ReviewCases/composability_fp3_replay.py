"""Replay the preserved FP3 fixture and try its identical request on two excluded paths."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from contracts_manifest_replay import B, S, digest, fixture, require
from fp3_run_native_replay import replay


def invoke(binary, revision, request, qualification, case, case_dir):
    case_dir.mkdir()
    case_path = case_dir / "case.json"
    case_path.write_text(json.dumps(case, sort_keys=True) + "\n")
    request_path = case_dir / "request.json"
    request_path.write_bytes(request.read_bytes())
    # Match the original fixture's isolated lookup root. The ordered native
    # steps, request and qualification record still come from the original replay.
    cmd = ["bwrap", "--ro-bind", "/", "/", "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/usr/share",
           "--dir", "/usr/share/cfdlean", "--bind", str(case_dir), str(case_dir),
           "--ro-bind", str(qualification.parent), "/usr/share/cfdlean/fp3-qualified",
           str(binary), "--case", "case.json", "--output", "output", "--guarantees", "request.json",
           "--e1i-budget", "1/262144", "--e1i-width", "1/262144"]
    process = subprocess.run(cmd, cwd=case_dir, capture_output=True, timeout=90,
                             env={**os.environ, "CFDLEAN_REVISION": revision})
    require(process.returncode == 0, process.stderr.decode())
    manifest = json.loads((case_dir / "output/run.json").read_bytes())
    guarantees = manifest["guarantees"]
    require(manifest["revision"] == revision and manifest["steps"] == case["time"]["steps"]
            and manifest["final_time"] > 0, "missing native trajectory on the excluded certificate route")
    require(manifest["case"]["sha256"] == digest(case_path) and guarantees["request_sha256"] == digest(request),
            "excluded certificate route used different case or request bytes")
    evidence = {"case_sha256": digest(case_path), "request_sha256": guarantees["request_sha256"],
                "executable_sha256": digest(binary), "steps": manifest["steps"]}
    return manifest, guarantees, evidence


def refuse(binary, revision, request, qualification, case, case_dir, expected):
    manifest, guarantees, evidence = invoke(binary, revision, request, qualification, case, case_dir)
    claimed_executable = guarantees.get("executable_sha256")
    if case["scheme"].get("flux") == "hll":
        require(guarantees["replay"] is None and not guarantees["qualified_methods"] and claimed_executable is None,
                "HLL published certificate provenance")
    else:
        require(claimed_executable == digest(binary), "excluded certificate route used a different binary")
    observed = {}
    for family, result in guarantees["results"].items():
        require(result.get("status") == "unavailable" and not result.get("prefixes"),
                f"{family} issued evidence on an excluded path")
        observed[family] = result["reason"]
    require(observed == expected, f"certificate refusal differs: {observed}")
    if case["scheme"].get("flux") == "hll":
        require(manifest["interval_trajectory_certification"]["reason"] == "requires-rusanov-flux",
                "HLL legacy interval refusal differs")
    return evidence | {"outcomes": observed}


def check(binary, revision, toolchain, scientific_revision):
    with tempfile.TemporaryDirectory(prefix="cfdlean-composability-fp3-") as work:
        root = Path(work)
        original = replay(binary, revision, scientific_revision, toolchain, root)
        binary_hash = digest(binary)
        record = root / "fp3-qualified" / (binary_hash + ".json")
        require(original["executable_sha256"] == binary_hash
                and digest(record) == original["qualification_sha256"], "temporary qualification changed")
        internal = original["common_ssprk3"]["internal"]
        requests = [p for p in root.glob("case-*/request.json") if digest(p) == internal["request_sha256"]]
        request, = requests
        for producer in ("internal", "external"):
            results = original["common_ssprk3"][producer]["results"]
            for method in ("a-priori", S, B):
                row = results[method]
                require(row["status"] == "accepted" and [v["prefix"] for v in row["prefixes"]] == list(range(5)),
                        f"{producer} {method} did not issue all original prefixes")
        _, control, evidence = invoke(binary, revision, request, record, fixture("ssprk3"), root / "adapter-first-order")
        actual = control["results"]["a-priori"]
        require(control["executable_sha256"] == binary_hash and actual == internal["results"]["a-priori"]
                and actual["native_qualification"] == digest(record), "adapter did not load the temporary qualification")
        original["adapter_first_order"] = evidence | {"qualification_sha256": actual["native_qualification"],
                                                      "certified_prefixes": len(actual["prefixes"])}
        muscl = fixture("ssprk3")
        muscl["scheme"].update(reconstruction="muscl", limiter="vanleer")
        hll = fixture("ssprk3")
        hll["scheme"]["flux"] = "hll"
        refusals = {
            "muscl": refuse(binary, revision, request, record, muscl, root / "muscl",
                            {"a-priori": "path-unavailable", B: "requires-first-order-reconstruction",
                             S: "requires-first-order-reconstruction"}),
            "hll": refuse(binary, revision, request, record, hll, root / "hll",
                          dict.fromkeys(("a-priori", B, S), "requires-rusanov-flux")),
        }
        # Leave the record inside the temporary work directory. Its digest,
        # the observed results and the executable identity are sufficient evidence.
        original.pop("fixture_qualification")
        original["composability_refusals"] = refusals
        return original


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("revision")
    parser.add_argument("scientific_revision")
    parser.add_argument("toolchain", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.executable.resolve(), args.revision, args.toolchain.resolve(),
                           args.scientific_revision), sort_keys=True))
