"""Cross-check finite-volume block selections and their scoped evidence."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
from itertools import product
import json
import struct
from pathlib import Path
import subprocess
import tempfile

from contracts_manifest_replay import digest, require
from composability_claim_scopes import matrix_drift_controls, verify_scopes

ROOT = Path(__file__).resolve().parents[2]
SPEC = ROOT / "specifications"
MATRIX = SPEC / "CONTRACTS-COMPOSABILITY-matrix.json"
RESULTS = SPEC / "CONTRACTS-COMPOSABILITY-results.json"
SELECTOR = ("model", "geometry", "reconstruction", "limiter", "flux", "integrator", "domain", "schedule")
DEFAULTS = {
    "reconstruction": "first-order", "limiter": None, "flux": "default",
    "integrator": "fe", "domain": "absent", "schedule": "fixed",
}
MUTATIONS = {
    "swap-boundary": lambda case: case.update(boundary_condition={
        "kind": "prescribed" if case["model"]["name"] == "euler" else "copy-owner"
    }),
    "excess-cfl": lambda case: case["time"].update(cfl_max=1.125),
    "unchanged": lambda case: None,
}


def read(path):
    return json.loads(path.read_bytes())


def matches(when, row):
    return all(row[axis] in choices if isinstance(choices, list) else row[axis] == choices
               for axis, choices in when.items())


def describe(matrix, selection):
    row = DEFAULTS | selection
    geometry = matrix["geometries"][row["geometry"]]
    boundary = geometry["boundary"]
    row["dimension"] = geometry["dimension"]
    row["boundary"] = boundary[row["model"]] if isinstance(boundary, dict) else boundary
    row["transfer"] = matrix["default_transfer"][row["model"]] if row["flux"] == "default" else row["flux"]
    limiter = matrix["default_limiter"] if row["limiter"] == "default" else row["limiter"]
    aliases = [alias["operator"] for alias in matrix["limiter_aliases"] if matches(alias["when"], row)]
    row["limiter_operator"] = aliases[0] if aliases else limiter
    return row


def selections(matrix):
    for (model, geometry, reconstruction, flux, integrator, domain) in product(
        matrix["models"], matrix["geometries"], matrix["reconstructions"],
        matrix["flux_selectors"], matrix["integrators"], matrix["domain_modes"],
    ):
        for limiter in matrix["reconstructions"][reconstruction]:
            row = describe(matrix, dict(model=model, geometry=geometry, reconstruction=reconstruction,
                                        limiter=limiter, flux=flux, integrator=integrator, domain=domain))
            yield row
            if geometry == "triangles" and reconstruction == "first-order" and domain == "absent":
                for schedule in ("fixed-cfl", "adaptive"):
                    yield row | {"schedule": schedule}
            if geometry != "triangles" and reconstruction == "first-order" and domain == "absent" and flux == "default":
                for schedule in matrix["driver_refinement"]["periodic_schedules"]:
                    yield row | {"schedule": schedule}


def exclusions(matrix, row):
    return [rule for rule in matrix["exclusions"] if matches(rule["when"], row)]


def scoped_guarantees(matrix, row):
    return {prop: [r["id"] for r in matrix["guarantees"]
                   if r["property"] == prop and matches(r["when"], row)]
            for prop in matrix["nonclaims"]}


def raw_type(audit, declaration):
    item = audit.get(declaration, {})
    require(item.get("kind") == "theorem" and isinstance(item.get("raw_type"), str)
            and not item.get("unsafe") and set(item.get("axioms", ())) <= {
                "propext", "Classical.choice", "Quot.sound",
            }, f"invalid audited theorem: {declaration}")
    return item["raw_type"]


def accepted_catalog(declaration, catalog, pinned, audit):
    require(catalog.get(declaration, {}).get("status") == "accepted",
            f"missing or non-accepted catalog entry: {declaration}")
    require(pinned.get(declaration, {}).get("raw_type") == raw_type(audit, declaration),
            f"audited raw type differs from pin: {declaration}")


def evidence_catalog(matrix):
    catalog = {row["name"]: row for row in read(ROOT / "catalog/theorems.json")["theorems"]}
    pinned = read(ROOT / "evidence/raw-types.json")["theorems"]
    audit = read(ROOT / "evidence/verification.json")["declarations"]
    projected = read(SPEC / "CONTRACTS-C3-projected-burgers-disposition.json")
    declarations = {}
    for key, source in matrix["evidence_sources"].items():
        result = read(SPEC / source["map"])
        acceptance = ROOT / "reviews/CONTRACTS" / source["acceptance"]
        require(result["status"] in {"accepted", "implementation accepted"} and acceptance.is_file(),
                f"missing accepted record for {key}")
        if "acceptance_record" in result:
            require(ROOT / result["acceptance_record"] == acceptance, f"wrong acceptance record for {key}")
        expected_authority = "owner" if "repository owner accepted" in acceptance.read_text() else "independent"
        require(source["authority"] == expected_authority, f"wrong acceptance authority for {key}")
        claims = declarations[key] = {}
        for claim in result["results"]:
            claim_id = claim["id"]
            targets = claim["declarations"]
            claims[claim_id] = []
            if source["pins"] == "fp-comparator":
                verification = claim.get("verification", {})
                if "comparator" in verification:
                    challenge = read(ROOT / verification["comparator"])
                    expected = verification.get("declarations", [verification.get("declaration")])
                    require(challenge["theorem_names"] == expected, f"{claim_id} does not bind the comparator")
                require(targets == claim.get("planned_declarations", targets),
                        f"{claim_id} differs from its capture binding")
            for name in targets:
                if (key, claim_id, name) == (projected["milestone"], projected["result"],
                                              projected["archived_declaration"]):
                    active = projected["successor"]
                    digest_of_type = hashlib.sha256(raw_type(audit, active).encode()).hexdigest()
                    require(digest_of_type == projected["successor_raw_type_sha256"],
                            f"wrong projected Burgers successor: {active}")
                    accepted_catalog(active, catalog, pinned, audit)
                    claims[claim_id].append(active)
                    continue
                if source["pins"] == "catalog":
                    accepted_catalog(name, catalog, pinned, audit)
                elif source["pins"] == "map-raw-types":
                    digest_of_type = hashlib.sha256(raw_type(audit, name).encode()).hexdigest()
                    require(digest_of_type == result["raw_type_sha256"].get(name), f"wrong map raw type: {name}")
                else:
                    require(source["pins"] == "fp-comparator", f"unknown pin scheme: {source['pins']}")
                    if name in audit:
                        raw_type(audit, name)
                claims[claim_id].append(name)
    accepted_catalog(matrix["entropy_context"]["declaration"], catalog, pinned, audit)
    return declarations


def verify_matrix(matrix):
    require(matrix["schema_version"] == 1, "unsupported matrix version")
    evidence = evidence_catalog(matrix)
    groups = matrix["guarantees"]
    require(len({rule["id"] for rule in groups}) == len(groups), "duplicate guarantee rule")
    for rule in groups:
        require(rule["property"] in matrix["nonclaims"] and rule["property"] != "entropy",
                f"out-of-scope guarantee {rule['id']}")
        require(rule["bindings"] and rule["hypotheses"], f"incomplete guarantee {rule['id']}")
        for source, claims in rule["bindings"].items():
            require(claims and all(claim in evidence.get(source, {}) for claim in claims),
                    f"unbound guarantee {rule['id']} in {source}")
    admitted = [row for row in selections(matrix) if not exclusions(matrix, row)]
    verify_scopes(matrix, admitted, scoped_guarantees)
    rejected_mutations = matrix_drift_controls(matrix, admitted, scoped_guarantees)
    result = read(RESULTS)
    require(digest(MATRIX) == result["matrix_sha256"], "frozen matrix bytes differ")
    return {"sources": evidence, "matrix_drift_controls": rejected_mutations}


def case_file(matrix, row):
    fixture = matrix["fixture"]
    geometry = matrix["geometries"][row["geometry"]]
    if "case" in geometry:
        case = read(ROOT / geometry["case"][row["model"]])
    elif row["dimension"] == 1:
        case = {"schema_version": 1, "mesh": {"cells": fixture["line_cells"], "grading": geometry["grading"]}}
    else:
        case = {"schema_version": 2, "mesh": {"kind": "periodic-2d", "cells": fixture["grid_cells_per_axis"],
                                              "shear": geometry["shear"]}}
    if "case" not in geometry:
        model = row["model"]
        case["model"] = {"name": model}
        initial = {"sampling": {"kind": "center"}}
        if model == "euler":
            case["model"]["gamma"] = 2
            velocity = "0.125" if row["dimension"] == 1 else ["0.125", "0.0625"]
            initial.update(density="1+sin(2*pi*x)/8", velocity=velocity, pressure="1")
        else:
            expression = "1+sin(2*pi*x)/8" if row["dimension"] == 1 else "1+sin(2*pi*(x+y))/8"
            initial["u"] = expression
        case["initial_condition"] = initial
    scheme = {"reconstruction": row["reconstruction"]}
    if row["limiter"] not in (None, "default"):
        scheme["limiter"] = row["limiter"]
    if row["reconstruction"] == "weno-js5":
        scheme["weno_epsilon"] = fixture["weno_epsilon"]
    if row["flux"] != "default":
        scheme["flux"] = row["flux"]
    if row["domain"] != "absent":
        domain = {"mode": row["domain"]}
        if row["model"] == "burgers":
            domain["bounds"] = fixture["burgers_bounds"]
        scheme["invariant_domain"] = domain
    case["scheme"] = scheme
    time = {"integrator": row["integrator"], "policy": "fixed"}
    if row["geometry"] == "triangles" and row["schedule"] == "fixed":
        time.update(dt=fixture["indexed_dt"], steps=fixture["steps"])
    else:
        time.update(cfl=fixture["cfl"], cfl_max=fixture["cfl_max"])
        if row["schedule"] == "adaptive":
            time.update(policy="adaptive", final_time=fixture["final_time"])
        else:
            time["steps"] = fixture["steps"]
    case["time"] = time
    case["output"] = {"snapshot_every": 1}
    return case


def expect_decode(matrix, row, case, decoded):
    expected = case["mesh"]
    actual = decoded["mesh"]
    require(decoded["model"]["name"] == row["model"], "decoded model differs")
    require(decoded["schema_version"] == case["schema_version"], "decoded schema differs")
    if row["dimension"] == 1:
        require(actual["grading"]["kind"] == expected["grading"]["kind"], "decoded grading differs")
        widths = decoded["widths"]
        require((len(set(widths)) == 1) == (row["geometry"] in {"line-uniform", "line-equal-widths"}),
                "decoded widths use the wrong geometry")
    else:
        require(actual["kind"] == expected["kind"], "decoded 2D topology differs")
        if row["geometry"] == "triangles":
            require(len(decoded["boundary_condition"]["state"]) == len(expected["boundaries"]),
                    "decoded indexed boundary size differs")
        else:
            shear = str(struct.unpack(">Q", struct.pack(">d", expected["shear"]))[0])
            require(actual["shear_word"] == shear, "decoded shear differs")
    cells = len(expected["cells"]) if isinstance(expected["cells"], list) else expected["cells"]
    require(actual["cells"] == cells, "decoded cell count differs")
    scheme = decoded.get("scheme", {})
    require(scheme.get("reconstruction", "first-order") == row["reconstruction"], "decoded reconstruction differs")
    require(scheme.get("flux") == (None if row["flux"] == "default" else row["flux"]), "decoded flux differs")
    limiter = matrix["default_limiter"] if row["limiter"] == "default" else row["limiter"]
    require(scheme.get("limiter") == limiter, "decoded limiter differs")
    require(decoded["time"]["integrator"] == row["integrator"]
            and decoded["time"]["policy"] == case["time"]["policy"], "decoded time selection differs")
    return {"schema": decoded["schema_version"], "model": decoded["model"]["name"], "mesh": actual,
            "scheme": scheme, "time": decoded["time"]}


def contains_diagnostic(rule, stderr):
    values = rule["diagnostic"]
    return any(s in stderr for s in (values if isinstance(values, list) else [values]))


def decode_control(binary, matrix, work, index, row, rules, mutation="unchanged"):
    case = case_file(matrix, row)
    MUTATIONS[mutation](case)
    path = work / f"{index}.json"
    path.write_text(json.dumps(case, sort_keys=True) + "\n")
    output = subprocess.run([binary, path], capture_output=True, text=True, timeout=30)
    key = {axis: row[axis] for axis in SELECTOR}
    if not rules:
        require(output.returncode == 0, f"{key}: {output.stderr}")
        decoded = expect_decode(matrix, row, case, json.loads(output.stdout))
        return {"selector": key, "case_sha256": digest(path), "decoded": decoded,
                "guarantees": scoped_guarantees(matrix, row)}
    observed = [rule["id"] for rule in rules if contains_diagnostic(rule, output.stderr)]
    require(output.returncode == 1 and not output.stdout and observed, f"{key}: {output.stderr}")
    return {"selector": key, "case_sha256": digest(path), "excluded": observed, "mutation": mutation, "reason": output.stderr.strip()}


def decoder_report(binary, matrix):
    controls = [(row, exclusions(matrix, row), "unchanged") for row in selections(matrix)]
    controls += [(describe(matrix, rule["select"]), [rule], rule["mutation"])
                 for rule in matrix["negative_fixtures"]]
    with tempfile.TemporaryDirectory(prefix="cfdlean-composability-decode-") as directory:
        with ThreadPoolExecutor(max_workers=2) as executor:
            rows = list(executor.map(
                lambda indexed: decode_control(binary, matrix, Path(directory), indexed[0], *indexed[1]),
                enumerate(controls)))
    excluded = Counter(reason for row in rows for reason in row.get("excluded", []))
    expected = {r["id"] for r in matrix["exclusions"] + matrix["negative_fixtures"]}
    require(excluded.keys() == expected, f"no matching decoder observation for {expected - excluded.keys()}")
    supported = sum("decoded" in row for row in rows)
    return {"supported": supported, "excluded": len(rows) - supported,
            "exclusion_counts": dict(excluded), "rows": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case-check", type=Path)
    args = parser.parse_args()
    matrix = read(MATRIX)
    report = {"matrix_sha256": digest(MATRIX), **verify_matrix(matrix)}
    if args.case_check:
        report["decoder"] = decoder_report(args.case_check.resolve(), matrix)
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
