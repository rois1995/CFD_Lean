"""Check the frozen periodic rate statement and the archived Lean replay output."""

import argparse
import hashlib
import json
from pathlib import Path


PREFIX = "C3_PERIODIC_RATE "
CROSSWALK = "CFDLean.Verification.ContractsC3PeriodicRateArchive.sharedRatePremises"


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def check_statement(ledger, proposal, active):
    statement = proposal.split(b"```lean\n", 1)[1].split(b"```\n", 1)[0]
    if sha256(statement) != ledger["proposed_burgers_statement_sha256"]:
        raise ValueError("Periodic Burgers CFL source statement differs from the frozen proposal")
    if statement.rstrip(b"\n") + b" := by\n" not in active:
        raise ValueError("Periodic Burgers CFL theorem must elaborate the exact reviewed statement")


def records(log):
    rows = {}
    for line in log.splitlines():
        _, marker, payload = line.partition(PREFIX)
        if marker:
            row = json.loads(payload)
            name = row["name"]
            if name in rows:
                raise ValueError(f"Periodic rate replay repeated declaration: {name}")
            rows[name] = row
    return rows


def check_archive(ledger, log):
    names = ledger["archived_statements"]
    rows = records(log)
    if set(rows) != names.keys() | {CROSSWALK}:
        raise ValueError("Periodic rate archive did not compile the exact reviewed declaration inventory")
    for name, binding in names.items():
        row = rows[name]
        if (sha256(row["raw_type"].encode()) != binding["raw_type_sha256"]
                or set(row["axioms"]) != set(binding["axioms"])):
            raise ValueError(f"Archived periodic rate theorem differs from its fixed type or axioms: {name}")
    allowed = {axiom for binding in names.values() for axiom in binding["axioms"]}
    if not set(rows[CROSSWALK]["axioms"]) <= allowed:
        raise ValueError("The periodic rate crosswalk introduces an axiom")
    return sha256(rows[CROSSWALK]["raw_type"].encode())


def check_active(ledger, log):
    unchanged = ledger["statement_unchanged"]
    burgers, = next(result["declarations"] for result in ledger["results"]
                    if result["id"] == "C3-PER-RATE-BURGERS")
    rows = records(log)
    if set(rows) != unchanged.keys() | {burgers}:
        raise ValueError("Periodic rate replay did not compile the exact active statements")
    allowed = {axiom for binding in ledger["archived_statements"].values() for axiom in binding["axioms"]}
    for name, row in rows.items():
        if not set(row["axioms"]) <= allowed:
            raise ValueError(f"The active periodic rate claim introduced an axiom: {name}")
    for name, binding in unchanged.items():
        if sha256(rows[name]["raw_type"].encode()) != binding["raw_type_sha256"]:
            raise ValueError(f"The active periodic advection statement changed type: {name}")
    pin = sha256(rows[burgers]["raw_type"].encode())
    if ledger["active_burgers_type_sha256"] not in (None, pin):
        raise ValueError("The active periodic Burgers statement differs from its fixed raw type")
    return pin


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ledger", type=Path)
    parser.add_argument("active", type=Path)
    parser.add_argument("--archive-log", type=Path)
    parser.add_argument("--active-log", type=Path)
    args = parser.parse_args()
    ledger = json.loads(args.ledger.read_bytes())
    check_statement(ledger, Path(ledger["scope"]).read_bytes(), args.active.read_bytes())
    if args.archive_log:
        print("Periodic rate premise crosswalk raw-type SHA-256:",
              check_archive(ledger, args.archive_log.read_text()))
    if args.active_log:
        print("Shared periodic Burgers raw-type SHA-256:", check_active(ledger, args.active_log.read_text()))


if __name__ == "__main__":
    main()
