#!/usr/bin/env python3
"""Check `lake env lean Audit.lean` output: every audited declaration uses only the three standard axioms, and every
FP-1, FP2 or FP3 satellite binding (and every control) is audited and named in its comparator
configurations, which name nothing else."""
import json
import pathlib
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main(path, audit="Audit.lean"):
    expected = len(re.findall(r"^#print axioms ", open(audit).read(), re.M))
    text = open(path).read()
    if re.search(r"^\S+:\d+:\d+: error", text, re.M):
        sys.exit("Audit.lean did not elaborate")
    seen = 0
    # Lean wraps long axiom lists over several lines; join each bracketed list first.
    text = re.sub(r"\[([^\]]*)\]", lambda m: "[" + " ".join(m.group(1).split()) + "]", text)
    for line in text.splitlines():
        m = re.match(r"'(\S+)' depends on axioms: \[(.*)\]", line)
        if m:
            seen += 1
            bad = {a.strip() for a in m.group(2).split(",")} - ALLOWED
            if bad:
                sys.exit(f"{m.group(1)} uses axioms outside the allowed set: {sorted(bad)}")
        elif re.match(r"'(\S+)' does not depend on any axioms", line):
            seen += 1
    if seen != expected:
        sys.exit(f"Audit printed {seen} axiom lines, expected {expected}")
    print(f"Axiom audit: {seen} declarations, all within {sorted(ALLOWED)}")
    check_bindings(set(re.findall(r"^'(\S+)' (?:depends|does not depend)", text, re.M)))


def check_bindings(audited):
    root = pathlib.Path(__file__).resolve().parent.parent
    record = json.loads((root / "specifications" / "FP1-results.json").read_text())
    groups = [(r["id"], r["declarations"], r["comparator"]) for r in record["results"]]
    groups.append(("controls", record["controls"]["theorems"], [record["controls"]["comparator"]]))
    fp2 = json.loads((root / "specifications/CONTRACTS-FP2-results.json").read_text())
    rows = {r["id"]: r for r in fp2["results"]}
    if list(rows) != ["FP2-LOCAL", "FP2-TRAJ", "FP2-RUN"] or len(rows) != len(fp2["results"]):
        sys.exit("Unexpected FP2 result set")
    archive = json.loads((root / "specifications" / "CONTRACTS-C3-uniform-array-archive-bindings.json").read_text())
    local = archive["fp2_comparator"]
    if (set(rows["FP2-LOCAL"]["declarations"]) != set(local["bindings"])
            or rows["FP2-LOCAL"]["comparator"] != [local["archive_config"]]):
        sys.exit("The signed original FP2 local comparator differs from the archived scope")
    contracts = {
        "FP2-TRAJ": ("FP2-trajectory", "Challenges.FP2Trajectory", {"trajectory_prefix"}),
    }
    for result, (config, challenge, names) in contracts.items():
        expected = {"CFDLeanFP.BurgersFE." + name for name in names}
        if set(rows[result]["declarations"]) != expected:
            sys.exit(f"Missing or unexpected bindings for {result}")
        target = json.loads((root / "fp" / "comparator" / f"{config}.json").read_text())
        if (target["definition_names"] or target["challenge_module"] != challenge
                or target["solution_module"] != "CFDLeanFP"):
            sys.exit(f"{result} requires its independent challenge with no definition holes")
    if rows["FP2-RUN"]["declarations"]:
        sys.exit("FP2-RUN requires a reviewed production amendment")
    for row in rows.values():
        if row["id"] != "FP2-LOCAL" and row["declarations"]:
            groups.append((row["id"], row["declarations"], row["comparator"]))
    run = json.loads((root / "specifications/CONTRACTS-FP2-run-amendment-results.json").read_text())
    row, = run["results"]
    config = "fp/comparator/FP2-run.json"
    if (row["id"] != "FP2-RUN" or row["declarations"] != ["CFDLeanFP.BurgersFE.manifest_sound"]
            or row["comparator"] != [config]):
        sys.exit("Missing or unexpected pure FP2-RUN binding")
    target = json.loads((root / config).read_text())
    if (target["definition_names"] or target["challenge_module"] != "Challenges.FP2Run"
            or target["solution_module"] != "CFDLeanFP"):
        sys.exit("FP2-RUN requires its independent challenge with no definition holes")
    groups.append((row["id"], row["declarations"], row["comparator"]))
    fp3 = json.loads((root / "specifications/CONTRACTS-FP3-results.json").read_text())
    fp3_rows = {r["id"]: r for r in fp3["results"]}
    fp3_contracts = {
        "FP3-BLEND": ("FP3-blend", "Challenges.FP3Blend", "blend_cell_finite"),
        "FP3-STEP": ("FP3-step", "Challenges.FP3Step", "step_bound"),
        "FP3-TRAJ": ("FP3-trajectory", "Challenges.FP3Trajectory", "ssprk3_trajectory_prefix"),
    }
    if list(fp3_rows) != list(fp3_contracts) or len(fp3_rows) != len(fp3["results"]):
        sys.exit("Unexpected FP3 result set")
    amendment = root / "specifications/CONTRACTS-FP3-run-amendment-results.json"
    if amendment.is_file():
        run = json.loads(amendment.read_text())
        rows = [r for r in run["results"] if r["id"] == "FP3-RUN-CHECK"]
        if len(rows) != 1:
            sys.exit("Missing or repeated FP3-RUN-CHECK result")
        fp3_rows["FP3-RUN-CHECK"] = rows[0]
        fp3_contracts["FP3-RUN-CHECK"] = ("FP3-run", "Challenges.FP3Run", "ssprk3_manifest_sound")
    for result, (config, challenge, name) in fp3_contracts.items():
        comparator = f"fp/comparator/{config}.json"
        declaration = "CFDLeanFP.BurgersFE." + name
        row = fp3_rows[result]
        verification = row.get("verification")
        if any(decl != declaration for decl in row["declarations"]):
            sys.exit(f"Unexpected accepted theorem for {result}")
        if verification is None:
            if row["declarations"]:
                sys.exit(f"{result} needs comparator verification before acceptance")
            continue
        if verification != {"declaration": declaration, "comparator": comparator}:
            sys.exit(f"Missing or unexpected bindings for {result}")
        target = json.loads((root / comparator).read_text())
        if (target["definition_names"] or target["challenge_module"] != challenge
                or target["solution_module"] != "CFDLeanFP" or target["theorem_names"] != [declaration]):
            sys.exit(f"{result} requires its independent challenge with no definition holes")
        groups.append((result, [declaration], [comparator]))
    if amendment.is_file():
        capture, = [r for r in run["results"] if r["id"] == "FP3-RUN-CAPTURE"]
        config = "fp/comparator/FP3-capture.json"
        declarations = ["CFDLeanFP.BurgersFE." + name for name in (
            "scheduled_step_emits_pure_output", "uniform_burgers_ssprk3_emits_observed_output",
            "ssprk3_emitted_prefix_is_captured")]
        if capture.get("verification") != {"declarations": declarations, "comparator": config}:
            sys.exit("Missing or unexpected FP3 driver capture bindings")
        target = json.loads((root / config).read_text())
        if (target["definition_names"] or target["challenge_module"] != "Challenges.FP3Capture"
                or target["solution_module"] != "CFDLeanFP" or target["theorem_names"] != declarations):
            sys.exit("FP3-RUN capture requires its independent challenge with no definition holes")
        groups.append((capture["id"], declarations, [config]))
    successors = ["CFDLeanFP.BurgersFE." + name for name in
                  ("shared_fe_reference", "shared_local_words", "shared_local_finite", "shared_local_defect")]
    shared_config = "fp/comparator/FP2-shared.json"
    if (shared_config != local["shared_config"]
            or set(successors) != {local["reference_binding"], *local["bindings"].values()}):
        sys.exit("The active FP2 local obligations differ from the shared archive crosswalk")
    shared = json.loads((root / shared_config).read_text())
    if (shared["definition_names"] or shared["challenge_module"] != "Challenges.FP2Shared"
            or shared["solution_module"] != "CFDLeanFP" or shared["theorem_names"] != successors
            or shared["permitted_axioms"] != ["propext", "Quot.sound", "Classical.choice"]):
        sys.exit("Unexpected C3 FP2 shared comparison scope")
    groups.append(("C3-FP2-SHARED", successors, [shared_config]))
    named = set()
    for config in sorted((root / "fp" / "comparator").glob("*.json")):
        named |= set(json.loads(config.read_text())["theorem_names"])
    bound = set()
    for result_id, declarations, configs in groups:
        in_configs = set()
        for config in configs:
            in_configs |= set(json.loads((root / config).read_text())["theorem_names"])
        for name in declarations:
            if name not in audited:
                sys.exit(f"{result_id}: {name} is not in the axiom audit")
            if name not in in_configs:
                sys.exit(f"{result_id}: {name} is not named in {configs}")
        bound |= set(declarations)
    if named != bound:
        sys.exit(f"Comparator configurations and bindings differ: {sorted(named ^ bound)}")
    print(f"Bindings: {len(bound)} declarations audited and replayed by {len(list((root / 'fp' / 'comparator').glob('*.json')))} configurations")


if __name__ == "__main__":
    main(*sys.argv[1:])
