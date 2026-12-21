"""Reconcile native stage receipts with independently derived F9 selector obligations."""

import argparse
import hashlib
import json
import re
from pathlib import Path

from f9_baseline_inventory import classified, refusal_keys


def active_options(source):
    def choices(key):
        groups = re.findall(rf'choice \(scheme\.at "{key}"\) \[([^]]+)\]', source)
        if len(groups) != 1:
            raise ValueError(f"unrecognized F9 option declaration for {key}")
        return set(re.findall(r'"([^"]+)"', groups[0]))

    methods = source.split("private def methodOf ", 1)[1].split("\ndef stageTableau ", 1)[0]
    profiles = source.split("def StageProfile.evidence ", 1)[1].split("\ndef StageProfile.diskLimit ", 1)[0]
    return {"flux": choices("flux"), "correction": choices("correction") | {"legacy"},
            "tableau": set(re.findall(r'^  \| "([^"]+)" => pure', methods, re.M)),
            "evidence": set(re.findall(r'^  \| .* => "(f9-[^"]+)"$', profiles, re.M))}


def check_active_options(source, expected):
    options = active_options(source)
    for axis, column in (("flux", 4), ("correction", 7), ("tableau", 9)):
        frozen = {key.split(".")[column] for key in expected}
        if options[axis] != frozen:
            raise ValueError(f"installed F9 option perimeter differs on {axis}: {sorted(options[axis] ^ frozen)}")
    if options["evidence"] != {"f9-stage-v1", "f9-spatial-v1"}:
        raise ValueError("the active F9 evidence profiles require a fresh route audit")


def selected_candidate_paths(receipts):
    for subdir in sorted(receipts.glob("f9-*")):
        path = subdir / "receipt.json"
        if not path.is_file():
            raise ValueError(f"{subdir.name}: missing installed selection receipt")
        yield path


def check_trace(receipt_path, receipt, product, executables):
    from check_f9_installed import canonical, decoded, digest_path
    from f9_executed_keys import executed_keys

    name = receipt["case"]
    case_path = product / "share/cfdlean/f9" / (name + ".json")
    case = json.loads(case_path.read_bytes())
    trace_path = receipt_path.parent / "run/f9-trace.json"
    trace = json.loads(trace_path.read_bytes())
    bound = trace["run"]
    for field, digest in (("case_sha256", digest_path(case_path)),
                          ("executable_sha256", executables[case["schema_version"]])):
        if receipt[field] != bound[field] or bound[field] != digest:
            raise ValueError(f"{receipt_path}: {field} does not match the trace and installation")
    payload_sha = hashlib.sha256(canonical(bound)).hexdigest()
    if trace["trace_sha256"] != payload_sha or receipt["trace_sha256"] not in (payload_sha, digest_path(trace_path)):
        raise ValueError(f"{receipt_path}: selector evidence does not bind the trace")
    if receipt["executed_selectors"] != executed_keys(case, trace, decoded):
        raise ValueError(f"{receipt_path}: reported selectors differ from verified trace visits")


def native_coverage(receipts, product=None):
    executables = {}
    if product is not None:
        for dimension in (1, 2):
            with (product / "bin" / f"fv{dimension}d").open("rb") as binary:
                executables[dimension] = hashlib.file_digest(binary, "sha256").hexdigest()
    keys = {}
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
        if product is not None:
            check_trace(path, receipt, product, executables)
        controls = receipt.get("checked_controls", [])
        if not isinstance(controls,list) or any(not isinstance(control,str) for control in controls):
            raise ValueError(f"{path}: invalid list of checked control IDs")
        for key in observed:
            keys.setdefault(key,set()).update(controls)
    if not keys:
        raise ValueError("no installed F9 selector receipts")
    return keys


def native_keys(receipts, product=None):
    return set(native_coverage(receipts, product))


def report(expected, observed):
    return {"required": len(expected), "observed": len(observed & expected),
            "missing": sorted(expected - observed), "unexpected": sorted(observed - expected)}


def missing_controls(expected, observed):
    return {key: sorted(expected[key] - observed[key])
            for key in sorted(expected.keys() & observed.keys()) if expected[key] - observed[key]}


def periodic_first_order_gaps(expected, observed):
    family = (key for key in expected if key.startswith("euler.periodic-line") and
              ".rusanov.first-order." in key)
    return sorted(key for key in family if expected[key] - observed.get(key, set()))


def refusal_dimensions(key):
    family = key.split(".")[1]
    return {"historical-window-on-f9-path": {1}, "invalid-affine-chart": {2}}.get(family, {1, 2})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("receipts", type=Path)
    parser.add_argument("--install", type=Path, required=True)
    parser.add_argument("--require-complete", action="store_true")
    args = parser.parse_args()
    catalog = args.root / "specifications/CONTRACTS-FV-EULER-HO-matrix.json"
    obligation = {row["id"]:set(row["controls"]) for row in classified(args.root, json.loads(catalog.read_bytes()))
                  if row["disposition"] == "adapter-missing"}
    source = args.root / "CFDLean/Exec/FV/Contracts/EulerHO/Options.lean"
    check_active_options(source.read_text(), obligation)
    observed = native_coverage(args.receipts, args.install)
    coverage = report(set(obligation), set(observed))
    coverage["missing_controls"] = missing_controls(obligation, observed)
    coverage["missing_periodic_first_order"] = periodic_first_order_gaps(obligation, observed)
    all_refusals = {key for key, _, _ in refusal_keys(args.root)}
    refused_path = args.receipts / "selector-refusals/receipt.json"
    refused = json.loads(refused_path.read_bytes())["refused_selectors"]
    for key, records in refused.items():
        if {record["dimension"] for record in records} != refusal_dimensions(key):
            raise ValueError(f"{key}: refusal missing on an installed driver")
    coverage["refusals"] = report(all_refusals, set(refused))
    print(json.dumps(coverage, indent=2, sort_keys=True))
    unexpected = coverage["unexpected"] or coverage["refusals"]["unexpected"]
    missing = coverage["missing"] or coverage["refusals"]["missing"] or coverage["missing_controls"]
    raise SystemExit(1 if unexpected or coverage["missing_periodic_first_order"] or
                     (args.require_complete and missing) else 0)
