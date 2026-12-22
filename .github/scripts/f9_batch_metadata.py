"""Pin a complete Actions artifact list and check the audit-relevant entries."""

from collections.abc import Callable
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


CHECKPOINT = re.compile(r"f9-batch-[0-9a-f]{64}-\d+-a\d+", re.ASCII)
MARKER = re.compile(r"f9-batch-plan-[0-9a-f]{64}-a\d+", re.ASCII)


def artifacts_by_id(pages):
    if not isinstance(pages, list) or not pages:
        raise ValueError("missing artifact pages")
    ids = {}
    total = pages[0]["total_count"]
    if type(total) is not int or total < 0:
        raise ValueError("invalid artifact count")
    for page in pages:
        if page["total_count"] != total or not isinstance(page["artifacts"], list):
            raise ValueError("inconsistent artifact pages")
        for record in page["artifacts"]:
            identity = record["id"]
            if (type(identity) is not int or identity <= 0 or identity in ids
                    or not isinstance(record["name"], str) or type(record["expired"]) is not bool):
                raise ValueError("invalid or duplicate artifact metadata")
            ids[identity] = record
    if len(ids) != total:
        raise ValueError("incomplete artifact list")
    return ids


def published_checkpoints(artifacts):
    return {i for i, record in artifacts.items()
            if not record["expired"] and CHECKPOINT.fullmatch(record["name"])}


def audit_scope(artifacts):
    return {i: (record["name"], record["expired"]) for i, record in artifacts.items()
            if CHECKPOINT.fullmatch(record["name"]) or MARKER.fullmatch(record["name"])}


def stable_pages(read: Callable[[], bytes], pause: Callable[[], None]):
    previous = None
    for attempt in range(5):
        if attempt:
            pause()
        try:
            raw = read()
            artifacts = artifacts_by_id(json.loads(raw))
        except (ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
            print(f"Artifact list attempt {attempt + 1}: {error}", file=sys.stderr)
            previous = None
            continue
        snapshot = {i: (item["name"], item["expired"]) for i, item in artifacts.items()}
        if snapshot == previous:
            return raw, artifacts
        previous = snapshot
    raise ValueError("could not pin two consecutive identical complete artifact lists")


def read_run_artifacts():
    repo = os.environ["GITHUB_REPOSITORY"]
    run = os.environ["GITHUB_RUN_ID"]
    return subprocess.check_output(
        ["gh", "api", "--paginate", "--slurp", f"/repos/{repo}/actions/runs/{run}/artifacts?per_page=100"])


if __name__ == "__main__":
    operation, filename = sys.argv[1:]
    path = Path(filename)
    if operation == "pin":
        raw, artifacts = stable_pages(read_run_artifacts, lambda: time.sleep(2))
        path.write_bytes(raw)
        print("present" if any(not expired for _, expired in audit_scope(artifacts).values()) else "empty")
    elif operation == "live":
        pinned = artifacts_by_id(json.loads(path.read_bytes()))
        current = artifacts_by_id(json.loads(read_run_artifacts()))
        if audit_scope(pinned) != audit_scope(current):
            raise SystemExit("Checkpoint or plan artifact metadata changed after pinning")
    else:
        raise SystemExit(f"unknown artifact metadata operation: {operation}")
