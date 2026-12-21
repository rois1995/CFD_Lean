"""Reconcile native stage receipts with independently derived F9 selector obligations."""

import argparse
import json
from pathlib import Path

from f9_baseline_inventory import classified, refusal_keys


def selected_candidate_paths(receipts):
    for subdir in sorted(receipts.glob("f9-*")):
        path = subdir / "receipt.json"
        if not path.is_file():
            raise ValueError(f"{subdir.name}: missing installed selection receipt")
        yield path


def native_keys(receipts):
    keys = set()
    for path in selected_candidate_paths(receipts):
        receipt = json.loads(path.read_bytes())
        if receipt["case"] != path.parent.name:
            raise ValueError(f"{path}: receipt identifies the wrong case")
        observed = receipt["executed_selectors"]
        if not observed or len(set(observed)) != len(observed):
            raise ValueError(f"{path}: empty or repeated observed selectors")
        for field in ("case_sha256", "executable_sha256", "trace_sha256"):
            digest = receipt[field]
            if len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest):
                raise ValueError(f"{path}: malformed {field}")
        keys.update(observed)
    if not keys:
        raise ValueError("no installed F9 selector receipts")
    return keys


def report(expected, observed):
    return {"required": len(expected), "observed": len(observed & expected),
            "missing": sorted(expected - observed), "unexpected": sorted(observed - expected)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("receipts", type=Path)
    parser.add_argument("--require-complete", action="store_true")
    args = parser.parse_args()
    catalog = args.root / "specifications/CONTRACTS-FV-EULER-HO-matrix.json"
    obligation = {row["id"] for row in classified(args.root, json.loads(catalog.read_bytes()))
                  if row["disposition"] == "adapter-missing"}
    coverage = report(obligation, native_keys(args.receipts))
    all_refusals = {key for key, _, _ in refusal_keys(args.root)}
    refused_path = args.receipts / "selector-refusals/receipt.json"
    refused = json.loads(refused_path.read_bytes())["refused_selectors"]
    for key, records in refused.items():
        if {record["dimension"] for record in records} != {1, 2}:
            raise ValueError(f"{key}: refusal missing on an installed driver")
    coverage["refusals"] = report(all_refusals, set(refused))
    print(json.dumps(coverage, indent=2, sort_keys=True))
    unexpected = coverage["unexpected"] or coverage["refusals"]["unexpected"]
    missing = coverage["missing"] or coverage["refusals"]["missing"]
    raise SystemExit(1 if unexpected or (args.require_complete and missing) else 0)
