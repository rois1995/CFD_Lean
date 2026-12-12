#!/usr/bin/env python3
"""Compare kernel-checked periodic residual transports with compiled live types."""

import argparse
from hashlib import sha256
import json
from pathlib import Path


PREFIX = "C3_PERIODIC_RESIDUAL "


def records(path):
    result = {}
    for line in path.read_text().splitlines():
        _, marker, payload = line.partition(PREFIX)
        if not marker:
            continue
        row = json.loads(payload)
        if row["name"] in result:
            raise ValueError(f"{path}: duplicate declaration {row['name']}")
        result[row["name"]] = row
    return result


def digest(raw_type):
    return sha256(raw_type.encode()).hexdigest()


def compare(ledger, archived, live):
    bindings = ledger["statement_bindings"]
    unchanged = next(row["statement_unchanged"] for row in ledger["results"]
                     if row["id"] == "C3-PER-RESIDUAL-REFINE")
    equations = next(row["declarations"] for row in ledger["results"]
                     if row["id"] == "C3-PER-RESIDUAL-SCATTER")
    if set(live) != bindings.keys() | unchanged.keys() or set(archived) != set(live) | set(ledger["retired"]):
        raise ValueError("Periodic residual replay does not cover the frozen declaration scope")
    if [archived[name]["equation"] for name in ledger["retired"]] != equations:
        raise ValueError("Periodic residual replay used different scatter equations")
    verified = {}
    for name, binding in bindings.items():
        row = archived[name]
        replacement = digest(row["replacement_raw_type"])
        if (row["equality"] != binding["baseline_proposition_equality"]
                or row["transport"] != binding["baseline_transport"]
                or digest(row["raw_type"]) != binding["archived_raw_type_sha256"]
                or row["replacement_raw_type"] != live[name]["raw_type"]
                or row["replacement_instance_type"] != live[name]["instance_type"]
                or binding["replacement_raw_type_sha256"] not in (None, replacement)):
            raise ValueError(f"Periodic residual archived or replacement binding differs: {name}")
        verified[name] = replacement
    for name, expected in unchanged.items():
        if digest(archived[name]["raw_type"]) != expected or digest(live[name]["raw_type"]) != expected:
            raise ValueError(f"Periodic residual replay changed an indexed FE type: {name}")
    return verified


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ledger", type=Path)
    parser.add_argument("archive_log", type=Path)
    parser.add_argument("live_log", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    result = compare(json.loads(args.ledger.read_text()), records(args.archive_log), records(args.live_log))
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(f"Checked {len(result)} transported periodic residual types and the unchanged indexed FE types")


if __name__ == "__main__":
    main()
