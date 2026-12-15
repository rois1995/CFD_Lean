"""Check the frozen compatibility selectors against the public native drivers."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import csv
from decimal import Decimal
import json
import os
from pathlib import Path
import subprocess
import tempfile

from contracts_manifest_replay import INTERVAL, M, digest, require
from finite_volume_composability import (
    MATRIX, MUTATIONS, ROOT, case_file, contains_diagnostic, describe, exclusions, read, scoped_guarantees,
    verify_matrix,
)

INTEGRATOR_NAMES = {"fe": "forward-euler", "ssprk2": "ssprk2", "ssprk3": "ssprk3"}
MACHINE_FAMILIES = {"burgers-dyadic", "burgers-muscl-dyadic", "burgers-shadow", "euler-dyadic"}
HLL_IDS = ["BLK-HLLX-REFINE", "BLK-HLLX-PATH", "BLK-EXT"]
BALANCE_TOLERANCE = Decimal("1e-12")


def line_ids(row):
    model, recon, time = row["model"], row["reconstruction"], row["integrator"]
    uniform = row["geometry"] == "line-uniform"
    if model == "burgers":
        if recon == "first-order":
            ids = (["FVA-B"] if time == "fe" else []) + ["E0-S"] if uniform else [
                "FVNA-F" if time == "fe" else "U-B1"
            ]
        elif recon == "muscl":
            ids = ["E0c-S" if uniform else "FVNA-M"]
        elif time == "ssprk2":
            ids = ["U-B1"]
        else:
            ids = ["B-F" if time == "fe" else "B-3"] + (["G-P"] if uniform else [])
    elif recon == "first-order":
        ids = ["FVA-E" if uniform else "FVNA-F"] if time == "fe" else ["U-S1"]
    elif recon == "weno-js5":
        ids = ["E-F"] + (["G-P"] if uniform else []) if time == "fe" else ["U-S1"]
    elif row["limiter_operator"] == "minmod":
        ids = ["E-F" if time == "fe" else "U-S1"]
    else:
        ids = ["U-L2"] + ([] if time == "fe" else ["U-S1"])
    return ids + ["U-I"]


def line_statement_keys(row, ids):
    model, recon, time, limiter = (row[k] for k in ("model", "reconstruction", "integrator", "limiter_operator"))
    uniform = row["geometry"] == "line-uniform"
    stage = {"fe": "Euler", "ssprk2": "Ssprk2", "ssprk3": "Ssprk3"}[time]
    direct = {
        "FVA-B": ["burgers_stepArray_refines", "burgers_stepArray_eq_shared"],
        "FVA-E": ["euler_refines"],
        "FVNA-F": [f"{model}_nonuniform_refines"],
        "E0-S": ["uniformBurgersSchedule_refines"],
        "E0c-S": [f"limiter{stage}StepArray_refines"],
        "FVNA-M": [f"nuLimiter{stage}StepArray_refines"],
        "U-B1": [f"burgers{'Weno' if recon == 'weno-js5' else 'Nonuniform'}{stage}_refines"],
        "B-F": ["burgersWenoStep_refines"],
        "B-3": ["burgersWenoSsprk3_refines"],
        "G-P": ["edge_uniform"],
        "E-F": ["eulerReconstructedStep_refines"],
        "U-S1": [f"euler{stage}Step_refines"],
        "U-L2": ["eulerMusclStep_refines"],
        "U-I": ["burgersStep_shared_dispatch" if model == "burgers" else "eulerStep_dispatch"],
    }
    keys = [name for claim in ids for name in direct[claim]]
    if uniform and recon == "first-order":
        if time == "fe":
            keys += ["burgers_step_bounds", "burgers_balance"] if model == "burgers" else [
                "euler_step_admissible", "euler_balance"
            ]
        elif model == "euler":
            keys += [f"euler_{time}_admissible"]
    if recon == "muscl" and limiter == "minmod":
        if model == "euler" and uniform:
            keys += ["euler_minmod_profile_domain"]
            if time == "fe":
                keys += ["euler_minmod_profile_admissible"]
        if model == "burgers" and time == "fe":
            keys += [f"{'uniform' if uniform else 'graded'}_minmod_stable"]
    return keys


def refinement_ids(row):
    if row["domain"] != "absent":
        group = "EULER" if row["model"] == "euler" else ("WENO" if row["domain"] == "scale" else "MUSCL")
        return ["BLK-HO-FE", "BLK-HO-PATH", f"BLK-HO-{group}"]
    if row["transfer"] == "hll":
        return HLL_IDS
    if row["dimension"] == 1:
        return [] if row["limiter"] == "barth-jespersen" else line_ids(row)
    if row["model"] == "euler" or row["reconstruction"] == "weno-js5":
        return []
    if row["geometry"] == "triangles":
        return ["BLK-HLLX-DRIVER", "BLK-INST", "BLK-PATH"]
    if row["limiter"] in (None, "default", "none", "barth-jespersen"):
        ids = ["MD-BURGERS-2D-C", "MD-BURGERS-2D-K", "MD-BURGERS-2D-R", "MD-BURGERS-2D-E"]
        return ids + (["MD-BURGERS-2D-S"] if row["integrator"] != "fe" else [])
    return []


def expected_driver(matrix, row, embedded):
    ids = refinement_ids(row)
    selected = row["limiter"]
    limiter = matrix["default_limiter"] if selected == "default" else selected
    schedule = ("adaptive-clipped" if row["schedule"] == "adaptive"
                else "fixed-benchmark-step" if row["geometry"] == "triangles" and row["schedule"] == "fixed"
                else "fixed-steps")
    expected = {"model": row["model"], "flux": row["transfer"], "reconstruction": row["reconstruction"],
                "time_integrator": INTEGRATOR_NAMES[row["integrator"]], "timestep_policy": schedule,
                "limiter": limiter, "exact_real_refinement": ids}
    if row["domain"] != "absent":
        expected["invariant_domain"] = row["domain"]
    blocked = ("unsupported-invariant-domain-reconstruction" if row["domain"] != "absent"
               else "requires-rusanov-flux" if row["transfer"] == "hll" else None)
    if row["dimension"] == 1:
        line = {"real_ids": [], "statements": [], "methods": [], "results": {}}
        expected["guarantees"] = line
        if blocked:
            line["unavailable"] = blocked
        else:
            line["real_ids"] = line_ids(row)
            line["statements"] = [embedded[name] for name in line_statement_keys(row, line["real_ids"])]
            methods = MACHINE_FAMILIES.intersection(scoped_guarantees(matrix, row)["machine"])
            # The plain output exposes the MC adapter's internal methods. A
            # separate native refusal tests the actual case-file BJ request.
            if row["model"] == "burgers" and selected == "barth-jespersen":
                methods = {"burgers-muscl-dyadic"}
            line["methods"] = sorted(methods)
    else:
        if row["domain"] != "absent":
            expected["guarantees"] = {"status": "unavailable", "reason": blocked}
        if blocked is None and row["geometry"] == "triangles" and row["model"] == "burgers":
            blocked = "unsupported-indexed-burgers"
        expected["certification"] = {
            "status": "unavailable" if blocked else "out-of-scope",
            "reason": blocked or "model-or-dimension",
            "requested_budget": None,
        }
    return expected


def normalize(manifest):
    fields = ("model", "flux", "reconstruction", "time_integrator", "timestep_policy", "limiter",
              "exact_real_refinement", "invariant_domain")
    result = {key: manifest[key] for key in fields if key in manifest}
    result.setdefault("exact_real_refinement", [])
    if manifest["mesh"]["dimension"] == 1:
        g = manifest["guarantees"]
        result["guarantees"] = {
            "real_ids": g["exact_real"]["legacy_refinement_ids"],
            "statements": g["exact_real"]["statements"],
            "methods": sorted(item["family"] for item in g["qualified_methods"] if item["available"]),
            "results": g["results"],
        }
        if g.get("status") == "unavailable":
            result["guarantees"]["unavailable"] = g["reason"]
    else:
        if "guarantees" in manifest:
            result["guarantees"] = manifest["guarantees"]
        result["certification"] = {key: manifest["certification"][key]
                                   for key in ("status", "reason", "requested_budget")}
    return result


def compare(expected, observed, accepted, catalog, label):
    ids = observed["exact_real_refinement"]
    require(set(ids) <= accepted, f"{label}: emitted unknown or non-accepted claim {set(ids) - accepted}")
    for statement in observed.get("guarantees", {}).get("statements", []):
        status = catalog.get(statement["declaration"])
        require(status is not None and status == statement["catalog_status"],
                f"{label}: incorrect acceptance status for {statement['declaration']}")
    for field in sorted(set(expected) | set(observed)):
        require(expected.get(field) == observed.get(field), f"{label}: driver drift in {field}")


def drift_controls(expected, accepted, catalog, candidate):
    variants = []
    missing = deepcopy(expected)
    missing["guarantees"]["statements"].pop()
    variants.append(("missing statement", missing))
    extra = deepcopy(expected)
    extra["guarantees"]["statements"].append({"declaration": candidate, "catalog_status": "accepted"})
    variants.append(("overstated statement", extra))
    selector = deepcopy(expected)
    selector["flux"] = "hll"
    variants.append(("selector drift", selector))
    for label, variant in variants:
        try:
            compare(expected, variant, accepted, catalog, label)
        except ValueError:
            continue
        raise ValueError(f"{label} passed the divergence check")
    return [label for label, _ in variants]


def balance(manifest, directory):
    with (directory / "diagnostics.csv").open(newline="") as stream:
        samples = list(csv.DictReader(stream))
    require(len(samples) == manifest["steps"] + 1 and int(samples[-1]["step"]) == manifest["steps"],
            "native control did not record every step")
    require(all(Decimal(entry["dt"]) > 0 for entry in samples[1:]), "nonpositive timestep in a completed run")
    errors = {}
    for field in manifest["components"]:
        key = f"integral_{field}"
        start = Decimal(samples[0][key])
        end = Decimal(samples[-1][key])
        loss = sum(Decimal(s["dt"]) * Decimal(s[f"boundary_rate_{field}"] or 0) for s in samples[1:])
        error = abs(end - start + loss)
        require(error <= BALANCE_TOLERANCE * max(1, abs(start), abs(end), abs(loss)), f"balance drift in {field}: {error}")
        errors[field] = str(error)
    return errors


def run_case(matrix, row, binary, revision, directory, request=None, flags=()):
    directory.mkdir()
    case = case_file(matrix, row)
    path = directory / "case.json"
    path.write_text(json.dumps(case, sort_keys=True) + "\n")
    args = [str(binary), "--case", str(path), "--output", str(directory / "run"), *flags]
    if request:
        request_path = directory / "request.json"
        request_path.write_text(json.dumps({"schema_version": 1, "methods": request}) + "\n")
        args += ["--guarantees", str(request_path)]
    result = subprocess.run(args, capture_output=True, text=True, timeout=60,
                            env={**os.environ, "CFDLEAN_REVISION": revision})
    return result, directory / "run", path


def native_control(matrix, row, binary, revision, embedded, accepted, catalog, directory):
    result, output, path = run_case(matrix, row, binary, revision, directory)
    require(result.returncode == 0, f"{row}: {result.stderr}")
    manifest_path = output / "run.json"
    manifest = read(manifest_path)
    require(manifest["revision"] == revision and manifest["steps"] > 0 and manifest["final_time"] > 0,
            f"{row}: wrong revision or empty run")
    geometry = matrix["geometries"][row["geometry"]]
    if row["dimension"] == 1:
        expected_kind = geometry["grading"]["kind"]
        expected_kind = "uniform" if expected_kind == "uniform" else f"case-{expected_kind}"
        cells = matrix["fixture"]["line_cells"]
    elif row["geometry"] == "triangles":
        expected_kind = "triangles"
        cells = 2
    else:
        expected_kind = "periodic-2d"
        cells = matrix["fixture"]["grid_cells_per_axis"] ** 2
        require(manifest["mesh"]["shear"] == geometry["shear"], f"{row}: runtime shear drift")
    require((manifest["mesh"]["kind"], manifest["mesh"]["dimension"], manifest["mesh"]["boundary"],
             manifest["mesh"]["cells"]) == (expected_kind, row["dimension"], row["boundary"], cells),
            f"{row}: runtime mesh drift")
    if row["geometry"] != "triangles":
        require(manifest["case"]["sha256"] == digest(path), "manifest case bytes differ")
    observed = normalize(manifest)
    compare(expected_driver(matrix, row, embedded), observed, accepted, catalog, str(row))
    snapshot = output / "snapshots" / f"solution_{manifest['steps']:06d}.csv"
    return {"selector": row, "case_sha256": digest(path), "manifest_sha256": digest(manifest_path),
            "normalized": observed, "steps": manifest["steps"], "final_snapshot_sha256": digest(snapshot),
            "balance_error": balance(manifest, output)}


def native_exclusion(matrix, witness, binary, work):
    row = describe(matrix, witness["selector"])
    case = case_file(matrix, row)
    MUTATIONS[witness["mutation"]](case)
    path = work / "case.json"
    work.mkdir()
    path.write_text(json.dumps(case, sort_keys=True) + "\n")
    require(digest(path) == witness["case_sha256"], f"{row}: decoder and driver cases differ")
    expected = [r for r in exclusions(matrix, row) + matrix["negative_fixtures"] if r["id"] in witness["excluded"]]
    result = subprocess.run([binary, "--case", path, "--output", work / "output"], capture_output=True,
                            text=True, timeout=30)
    require(result.returncode == 1 and not (work / "output/run.json").exists()
            and any(contains_diagnostic(r, result.stderr) for r in expected), f"{row}: {result.stderr}")
    return {"selector": witness["selector"], "case_sha256": digest(path), "reason": result.stderr.strip()}


def native_report(binaries, matrix, decoder, revision):
    theorem_rows = read(ROOT / "catalog/theorems.json")["theorems"]
    catalog = {entry["name"]: entry["status"] for entry in theorem_rows}
    accepted = {entry["id"] for entry in theorem_rows if entry["status"] == "accepted"}
    manifest_scope = matrix["manifest_status"]
    require((ROOT / manifest_scope["stage_acceptance"]).is_file(), "missing archived stage acceptance")
    ledger = read(ROOT / manifest_scope["archived_stage_bindings"])
    for record in ledger["bindings"]:
        if record["id"] == "MD-BURGERS-2D-S" and record.get("retired"):
            require(catalog.get(record["shared_successor"]) == "accepted",
                    f"unaccepted successor for archived stage {record['id']}")
            accepted.add(record["id"])
    embedded = read(ROOT / "catalog/fv1d-guarantee-claims.json")
    candidate, = manifest_scope["candidate_context"]
    require(catalog.get(candidate) == "candidate", "candidate context must follow its catalog status")
    positive = [describe(matrix, row["selector"]) for row in decoder["rows"] if "decoded" in row]
    negative = {}
    for row in decoder["rows"]:
        for reason in row.get("excluded", []):
            negative.setdefault(reason, row)
    with tempfile.TemporaryDirectory(prefix="cfdlean-composability-drivers-") as directory:
        root = Path(directory)
        with ThreadPoolExecutor(max_workers=2) as executor:
            rows = list(executor.map(lambda item: native_control(
                matrix, item[1], binaries[item[1]["dimension"]], revision,
                embedded, accepted, catalog, root / f"supported-{item[0]}"), enumerate(positive)))
        refusals = {name: native_exclusion(matrix, row, binaries[matrix["geometries"][row["selector"]["geometry"]]["dimension"]],
                                          root / name)
                    for name, row in negative.items()}
        bj = describe(matrix, {"geometry": "line-uniform", "model": "burgers",
                               "reconstruction": "muscl", "limiter": "barth-jespersen"})
        result, output, _ = run_case(matrix, bj, binaries[1], revision, root / "bj-request", {M: INTERVAL})
        require(result.returncode == 1 and "certificate requests for this uniform slope use mc" in result.stderr and not (output / "run.json").exists(),
                f"Barth–Jespersen request refusal drifted: {result.stderr}")
        refusals["barth-jespersen-1d-machine"] = {"reason": result.stderr.strip()}

        flags = ("--e1i-budget", "1/262144", "--e1i-width", "1/262144")
        cartesian = describe(matrix, {"geometry": "cartesian", "model": "burgers"})
        result, output, _ = run_case(matrix, cartesian, binaries[2], revision, root / "2d-interval", flags=flags)
        require(result.returncode == 1 and "2D cases do not support certification budgets" in result.stderr
                and not (output / "run.json").exists(), f"2D interval request refusal drifted: {result.stderr}")
        refusals["periodic-2d-machine"] = {"reason": result.stderr.strip()}
        guarded = describe(matrix, {"geometry": "cartesian", "model": "burgers",
                                    "reconstruction": "muscl", "domain": "check", "limiter": "vanleer"})
        result, output, _ = run_case(matrix, guarded, binaries[2], revision, root / "2d-guarded-interval", flags=flags)
        require(result.returncode == 0, f"2D guarded interval control failed: {result.stderr}")
        interval = read(output / "run.json")["interval_trajectory_certification"]
        require(interval == {"status": "unavailable", "reason": "unsupported-invariant-domain-reconstruction"},
                f"2D guarded interval disposition drifted: {interval}")
        refusals["guarded-periodic-2d-machine"] = interval
    sample = describe(matrix, {"geometry": "line-uniform", "model": "burgers"})
    flux_peer = sample | {"flux": "rusanov"}
    mc = bj | {"limiter": "mc"}
    substitutions = {}
    for label, left, right in (("default-rusanov", sample, flux_peer), ("barth-jespersen-mc", bj, mc)):
        first, = (r["final_snapshot_sha256"] for r in rows if r["selector"] == left)
        second, = (r["final_snapshot_sha256"] for r in rows if r["selector"] == right)
        require(first == second, f"{label} changed the selected state")
        substitutions[label] = first
    mutations = drift_controls(expected_driver(matrix, sample, embedded), accepted, catalog, candidate)
    return {"native_count": len(rows), "native": rows, "refusals": refusals, "drift_controls": mutations,
            "equivalent_substitutions": substitutions,
            "binaries": {binary.name: digest(binary) for binary in binaries.values()}, "revision": revision}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("decoder_report", type=Path)
    parser.add_argument("fv1d", type=Path)
    parser.add_argument("fv2d", type=Path)
    parser.add_argument("revision")
    args = parser.parse_args()
    inputs = read(args.decoder_report)
    matrix = read(MATRIX)
    verify_matrix(matrix)
    require(inputs["matrix_sha256"] == digest(MATRIX), "decoder report uses another matrix")
    result = native_report({1: args.fv1d.resolve(), 2: args.fv2d.resolve()}, matrix, inputs["decoder"], args.revision)
    print(json.dumps(result, sort_keys=True))
