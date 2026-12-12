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


def check_archive(ledger, log):
    names = ledger["archived_statements"]
    rows = {}
    for line in log.splitlines():
        _, marker, payload = line.partition(PREFIX)
        if marker:
            row = json.loads(payload)
            name = row["name"]
            if name in rows:
                raise ValueError(f"Periodic rate archive repeated declaration: {name}")
            rows[name] = row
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ledger", type=Path)
    parser.add_argument("active", type=Path)
    parser.add_argument("--archive-log", type=Path)
    args = parser.parse_args()
    ledger = json.loads(args.ledger.read_bytes())
    check_statement(ledger, Path(ledger["scope"]).read_bytes(), args.active.read_bytes())
    if args.archive_log:
        print("Periodic rate premise crosswalk raw-type SHA-256:",
              check_archive(ledger, args.archive_log.read_text()))


if __name__ == "__main__":
    main()
