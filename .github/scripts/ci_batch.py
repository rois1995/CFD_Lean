"""Run each installed case in isolation and retain failures alongside successful receipts."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from ci_plan import RUNNERS, contract


def run_case(key, row, archive, receipts):
    with tempfile.TemporaryDirectory(dir=archive.parent) as tmp:
        subprocess.run(["tar", "-xf", archive, "-C", tmp], check=True)
        install = Path(tmp) / archive.stem
        if (install / "revision.txt").read_text().splitlines()[0] != os.environ["GITHUB_SHA"]:
            raise ValueError("stale installed revision")
        args = ["/usr/bin/python3", RUNNERS[key], "--row", row, "--install", install,
                "--evidence", receipts if key == "f8" else receipts / row]
        if key != "f6":
            args += ["--baseline-binaries", install / "baseline"]
            args = ["sudo", "systemd-run", "--scope", "--quiet", "-p", "MemoryMax=4G",
                    "-p", "MemorySwapMax=0", "sudo", "-u", "#" + str(os.getuid()), *args]
        return subprocess.run(args).returncode


def execute(key, rows, archive, receipts):
    receipts.mkdir()
    status = dict.fromkeys(rows, "incomplete")
    def record():
        (receipts / "outcomes.json").write_text(json.dumps(status, sort_keys=True))
    record()
    for row in rows:
        print(f"::group::{row}", flush=True)
        code = run_case(key, row, archive, receipts)
        status[row] = "success" if code == 0 and (receipts / row / "receipt.json").is_file() else "failure"
        record()
        print(f"::endgroup::\n{row}: {status[row]} (exit {code})", flush=True)
    return int(any(value != "success" for value in status.values()))


if __name__ == "__main__":
    key = sys.argv[1]
    root = Path(os.environ["RUNNER_TEMP"])
    archive = root / ("f6-installed.tar" if key == "f6" else f"{key}-product.tar")
    rows = json.loads(os.environ["ROWS"])
    groups, _, _ = contract(key)
    if not any(rows in batches for batches in groups.values()):
        sys.exit("unknown or incomplete batch")
    subprocess.run(["sha256sum", "-c", archive.name + ".sha256"], cwd=root, check=True)
    sys.exit(execute(key, rows, archive, root / "receipts"))
