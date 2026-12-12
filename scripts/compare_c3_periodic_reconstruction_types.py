#!/usr/bin/env python3
"""Check compiled periodic reconstruction statement pins at both revisions."""

from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path


PREFIX = "C3_PERIODIC_RECONSTRUCTION "
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def records(path):
    result = {}
    for line in path.read_text().splitlines():
        _, marker, payload = line.partition(PREFIX)
        if marker:
            row = json.loads(payload)
            name = row["name"]
            if name in result:
                raise ValueError(f"{path}: duplicate declaration {name}")
            result[name] = row
    return result


def digest(row):
    return sha256(row["raw_type"].encode()).hexdigest()


def check_pinned(row, binding):
    if (digest(row) != binding["raw_type_sha256"]
            or set(row["axioms"]) != set(binding["axioms"])):
        raise ValueError(f"Periodic reconstruction historical type or axioms differ: {row['name']}")


def compare(ledger, archived, live, bridges):
    unchanged = ledger["statement_unchanged"]
    transported = ledger["transported_statements"]
    historical = ledger["archived_statements"]
    new = ledger["new_statements"]
    if set(archived) != unchanged.keys() | transported.keys() | historical.keys():
        raise ValueError("Periodic reconstruction archive does not cover every frozen historical declaration")
    if set(live) != unchanged.keys() | transported.keys() | new.keys():
        raise ValueError("Periodic reconstruction candidate does not cover every frozen shared declaration")
    if bridges.keys() != transported.keys():
        raise ValueError("Periodic reconstruction transport scope differs from the frozen claims")
    for name, binding in (unchanged | historical).items():
        check_pinned(archived[name], binding)
    for name in unchanged:
        check_pinned(live[name], unchanged[name])
        if live[name]["instance_type"] != archived[name]["instance_type"]:
            raise ValueError(f"Periodic reconstruction changed an unchanged elaborated type: {name}")
    for name, binding in transported.items():
        check_pinned(archived[name], binding["archived"])
    compiled = {}
    for name, binding in (transported | new).items():
        row = live[name]
        found = digest(row)
        axioms = set(row["axioms"])
        if (binding["live_raw_type_sha256"] not in (None, found)
                or axioms - ALLOWED_AXIOMS
                or name in new and binding["axioms"] is not None and axioms != set(binding["axioms"])):
            raise ValueError(f"Periodic reconstruction live type or axioms differ: {name}")
        compiled[name] = {"raw_type_sha256": found, "axioms": sorted(axioms)}
    for name, binding in transported.items():
        row = bridges[name]
        found = digest(row)
        if (row["transport"] != name + "_archiveTransport"
                or binding["crosswalk_raw_type_sha256"] not in (None, found)
                or row["raw_type"] != live[name]["raw_type"]
                or row["instance_type"] != live[name]["instance_type"]
                or set(row["axioms"]) - ALLOWED_AXIOMS):
            raise ValueError(f"Periodic reconstruction transported proposition differs from its active type: {name}")
        compiled[name]["crosswalk_raw_type_sha256"] = found
    return compiled


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("ledger", type=Path)
    parser.add_argument("archive_log", type=Path)
    parser.add_argument("candidate_log", type=Path)
    parser.add_argument("transports_log", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    ledger = json.loads(args.ledger.read_text())
    checked = compare(ledger, records(args.archive_log), records(args.candidate_log), records(args.transports_log))
    args.output.write_text(json.dumps(checked, indent=2, sort_keys=True) + "\n")
    missing = [
        f"{name}: {field}"
        for group, fields in (
            ("new_statements", ("live_raw_type_sha256", "axioms")),
            ("transported_statements", ("live_raw_type_sha256", "crosswalk_raw_type_sha256")),
            ("source_bindings", ("live_sha256",)),
            ("fixture_bindings", ("live_sha256",)),
        )
        for name, binding in ledger[group].items()
        for field in fields
        if binding[field] is None
    ]
    if missing:
        raise ValueError(f"Periodic reconstruction qualification pins are missing: {', '.join(missing)}")
    print(f"Checked compiled periodic reconstruction type and axiom records for {len(checked)} shared bindings")


if __name__ == "__main__":
    main()
