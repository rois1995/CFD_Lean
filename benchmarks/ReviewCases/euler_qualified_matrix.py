"""Repeat the frozen F7 and F8 Euler cases on a packaged pair of drivers."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from unittest.mock import patch

import f7_matrix

ROOT = f7_matrix.ROOT
sys.path.insert(0, str(ROOT / "scripts"))
import check_f8_installed as f8_matrix
import qualified_release as package
from qualified_release import require, sha256


FAMILIES = {
    "f7": (f7_matrix.MATRIX, Path(f7_matrix.__file__), f7_matrix.stage_cases, "certificate"),
    "f8": (f8_matrix.MATRIX, Path(f8_matrix.__file__), f8_matrix.stage_cases, "certified"),
}


def stage_cases(payload):
    for _, _, stage, _ in FAMILIES.values():
        stage(payload)
    for family, guide in (("f7", "f7-euler-face-policies.md"), ("f8", "f8-euler-boundaries.md")):
        target = payload / "share/cfdlean" / family / "guides"
        target.mkdir()
        content = (ROOT / "docs/guides" / guide).read_text()
        if family == "f7":
            content = content.replace("../../specifications/CONTRACTS-FV-EULER-FACE-matrix.json",
                                      "../acceptance-matrix.json")
            content = content.replace("../../specifications/CONTRACTS-FV-EULER-FACE-proposal.md",
                                      "../../../../proof/specifications/CONTRACTS-FV-EULER-FACE-proposal.md")
        (target / guide).write_text(content)

    migration = (ROOT / "docs/guides/upgrade-v0.6.md").read_text()
    migration = migration.replace("(f7-euler-face-policies.md)", "(../../f7/guides/f7-euler-face-policies.md)")
    (payload / "share/cfdlean/f8/guides/upgrade-v0.6.md").write_text(migration)


def run_matrix(installation, evidence, *, workers=1, baselines=None):
    """Run all rows with baselines, or the positive qualification subset before assembly."""
    fingerprints = {}
    for family, (matrix, script, _, certificate_kind) in FAMILIES.items():
        directory = evidence / family
        directory.mkdir(parents=True, exist_ok=True)
        args = ["--install", str(installation)]
        if baselines is not None:
            baseline = baselines[family]
            executables = ("fv1d", "fv2d")
            require(all((baseline / exe).is_file() for exe in executables),
                    f"{family}: historical comparison binaries are missing")
            revision = (baseline / "revision.txt").read_text().strip()
            require(revision == matrix["baseline"], f"{family}: wrong historical comparison revision")
            provenance = {"revision": revision, "executable_sha256": {exe: sha256(baseline / exe)
                                                                       for exe in executables}}
            (directory / "baseline.json").write_text(json.dumps(provenance, indent=2) + "\n")
            args += ["--baseline-binaries", str(baseline)]
        rows = [row for row in matrix["rows"] if baselines is not None or row["kind"] == certificate_kind]

        def run(row):
            row_id = row["id"]
            receipt_dir = directory / row_id
            receive = receipt_dir if family == "f7" else directory
            limits = ["--scope", "--quiet", "-p", f"MemoryMax={row['memory_mib']}M", "-p", "MemorySwapMax=0"]
            if os.environ.get("GITHUB_ACTIONS") == "true":
                scope = ["sudo", "-n", "systemd-run", *limits, "sudo", "-n", "-u", f"#{os.getuid()}"]
            else:
                scope = ["systemd-run", "--user", *limits]
            print(f"{family}: {row_id}", file=sys.stderr, flush=True)
            subprocess.run([*scope, sys.executable, str(script), "--row", row_id,
                            "--evidence", str(receive), *args], check=True)
            return row_id, sha256(receipt_dir / "receipt.json")

        with ThreadPoolExecutor(max_workers=workers) as pool:
            fingerprints[family] = dict(pool.map(run, rows))
        if baselines is not None:
            subprocess.run([sys.executable, str(script), "--compare", "--evidence", str(directory)],
                           stdout=sys.stderr, check=True)
    return fingerprints


def capture_certificates(payload, evidence, workers):
    stage_cases(payload)
    fingerprints = run_matrix(payload, evidence, workers=workers)
    for family, rows in fingerprints.items():
        destination = payload / "replay" / family
        destination.mkdir(parents=True, exist_ok=True)
        for row_id in rows:
            source = evidence / family / row_id
            shutil.copyfile(source / "receipt.json", destination / f"{row_id}.json")
            if family == "f7":
                shutil.copyfile(source / "f7-face-report.json", destination / f"{row_id}.report.json")
            else:
                shutil.copyfile(source / "verify.stdout", destination / f"{row_id}.verified.json")
                shutil.copyfile(source / "f8-trace.json", destination / f"{row_id}.trace.json")


def check_qualification_refusals(payload):
    """Refresh member and replay metadata so negatives probe validation beyond digests."""
    files = package.inventory(payload)
    methods = package.euler_methods(payload, files)
    read = package.read_json

    def refuse(mutations, expected):
        changed = {}
        for name, value in mutations.items():
            raw = package.canonical_json(value)
            changed[name] = files[name] | {"sha256": hashlib.sha256(raw).hexdigest(), "size": len(raw)}

        def read_mutated(path):
            name = path.relative_to(payload).as_posix()
            return mutations[name] if name in mutations else read(path)

        with patch.object(package, "read_json", side_effect=read_mutated):
            try:
                package.euler_methods(payload, files | changed)
            except package.QualificationError as failure:
                require(str(failure) == expected, str(failure))
            else:
                raise AssertionError(f"qualified package accepted altered {expected}")

    f7 = "replay/f7/near-vacuum.json"
    f7_error = "near-vacuum: missing accepted F7 replay at the declared scope"
    for field, malformed in (("schema_version", True), ("steps_verified", 1.5)):
        receipt = read(payload / f7)
        receipt["result"][field] = malformed
        refuse({f7: receipt}, f7_error)
    receipt = read(payload / f7)
    receipt["report_sha256"] = "0" * 64
    refuse({f7: receipt}, f7_error)
    report_path = "replay/f7/near-vacuum.report.json"
    report = read(payload / report_path)
    report["steps"][0]["dt_word"] = "0"
    receipt = read(payload / f7)
    receipt["report_sha256"] = hashlib.sha256(package.canonical_json(report)).hexdigest()
    refuse({f7: receipt, report_path: report}, "near-vacuum: F7 advance differs from the packaged case")

    for family, scope in (("f7", "FACE"), ("f8", "BOUNDARY")):
        result_map = f"proof/specifications/CONTRACTS-FV-EULER-{scope}-results.json"
        refuse({result_map: {"results": []}}, f"{family}: result map differs from the accepted scope")

    stem = "replay/f8/channel-2d-ssprk3"
    trace_file, replay_file, verified_file = f"{stem}.trace.json", f"{stem}.json", f"{stem}.verified.json"
    for mutation, reason in (
        ("native-dt", "native step schedule"),
        ("reference-order", "reference stage order"),
        ("reference-time", "reference stage time"),
        ("reference-ledger", None),
    ):
        trace, receipt, verified = [read(payload / name) for name in (trace_file, replay_file, verified_file)]
        step = trace["run"]["steps"][0]
        if mutation == "native-dt":
            step["dt_word"] = "0"
        elif mutation == "reference-order":
            step["reference"]["stages"].reverse()
        elif mutation == "reference-time":
            step["reference"]["stages"][0]["time"] = "1"
        else:
            step["reference"]["stages"][0]["amount_after"] = ["0"] * 4
        run_bytes = json.dumps(trace["run"], sort_keys=True, ensure_ascii=False, allow_nan=False,
                               separators=(",", ":")).encode()
        trace["trace_sha256"] = verified["trace_sha256"] = hashlib.sha256(run_bytes).hexdigest()
        receipt["result"]["trace_file_sha256"] = hashlib.sha256(package.canonical_json(trace)).hexdigest()
        if reason is not None:
            refuse({trace_file: trace, replay_file: receipt, verified_file: verified},
                   f"channel-2d-ssprk3: F8 {reason} differs from the packaged case")
            continue

        method = methods["f8-channel-2d-ssprk3"].copy()
        with tempfile.TemporaryDirectory(prefix="cfdlean-altered-ledger-") as directory:
            altered = Path(directory)
            for key in ("executable", "case"):
                name = method[key]
                (altered / name).parent.mkdir(parents=True, exist_ok=True)
                (altered / name).symlink_to(payload / name)
            for key, value in (("trace", trace), ("replay", receipt), ("verified", verified)):
                path = altered / method[key]
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(package.canonical_json(value))
                method[f"{key}_sha256"] = sha256(path)
            try:
                package.verify_euler_replay(altered, method, f8_matrix.ROWS["channel-2d-ssprk3"]["wall_seconds_cap"])
            except package.QualificationError as failure:
                require('"reason":"stage-ledger-mismatch"' in str(failure), str(failure))
            else:
                raise AssertionError("native package replay accepted a false exact-real ledger")
