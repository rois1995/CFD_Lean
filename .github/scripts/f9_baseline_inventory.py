"""Enumerate the current F8 selector and boundary branches from the pinned sources.

This census records available selector combinations. It does not infer a
high-order stencil or an entropy theorem from a decoder entry.
"""

from itertools import product
from pathlib import Path
import json
import re
import subprocess
import sys


def names(source, start, end):
    body = source.split(f"def {start} ", 1)[1].split(f"\n{end} ", 1)[0]
    return re.findall(r'^  \| .* => "([^"]+)"$', body, re.M)


def physical_v1_branches(physical_case, resolved, open_boundary):
    branch_names = names(resolved, "ResolvedBoundary.name", "def ResolvedBoundary.reflected")
    patch = physical_case.split("private def readPatch ", 1)[1].split("\nprivate def readInitial ", 1)[0]
    kinds = re.search(r'choice \(patch.at "kind"\) \[([^]]+)\]', patch)
    if kinds is None:
        raise ValueError("unrecognized historical patch selector")
    if "copy-owner" in branch_names and '"copy-owner"' not in kinds[1]:
        branch_names.remove("copy-owner")
    return branch_names + names(open_boundary, "OpenData.name", "def dotArea")


def derive(root):
    boundary = root / "CFDLean/Exec/FV/Contracts/EulerBoundary"
    physical_case = (boundary / "PhysicalCase.lean").read_text()
    resolved = (boundary / "BoundaryExecution.lean").read_text()
    open_boundary = (boundary / "Open.lean").read_text()
    stage = (boundary / "StageExecution.lean").read_text()

    def selector(key):
        pattern = rf'choice \(\w+\.at "{key}"\) \[(.*?)\]'
        matches = re.findall(pattern, physical_case)
        if len(matches) != 1:
            raise ValueError(f"cannot identify unique physical selector {key}")
        return re.findall(r'"([^"]+)"', matches[0])

    branch_names = physical_v1_branches(physical_case, resolved, open_boundary)
    mesh = re.search(
        r'\[if dimension == 1 then "([^"]+)" else "([^"]+)"\]', physical_case
    )
    if mesh is None or len(set(branch_names)) != len(branch_names) or not branch_names:
        raise ValueError("unrecognized physical mesh dispatch or branch names")
    if "Fixed2D.firstTraces" not in stage or "fixedRusanov model" not in stage:
        raise ValueError("re-audit the stage dispatch and its bindings")

    axes = (mesh.groups(), selector("reconstruction"), selector("flux"),
            selector("integrator"), branch_names)
    return {
        "revision": subprocess.check_output(
            ["git", "-C", root, "rev-parse", "HEAD"], text=True
        ).strip(),
        "f8_selector_cases": [
            {
                "id": ".".join(values),
                **dict(zip(("geometry", "reconstruction", "flux", "integrator", "branch"),
                           values, strict=True)),
            }
            for values in product(*axes)
        ],
    }


def proposed_keys(root):
    """Expand the baseline provider axes for F9 disposition, including adapter gaps.

    These are obligations to assess. Inclusion does not assert that a
    geometry has a particular stencil or that a run will be admissible.
    """
    schema = (root / "CaseFile/Schema.lean").read_text()
    speed = (root / "CFDLean/Exec/FV/Contracts/EulerFace/Prepared.lean").read_text()
    historical = derive(root)["f8_selector_cases"]

    def schema_list(decl):
        line, = re.findall(rf"^def {decl} : List String := \[([^]]+)\]", schema, re.M)
        return re.findall(r'"([^"]+)"', line)

    decoder = (root / "CFDLean/Exec/FV/Contracts/EulerHO/Options.lean").read_text()
    corrections = names(decoder, "Correction.name", "structure Scheme")
    if len(corrections) != len(set(corrections)) or "none" not in corrections:
        raise ValueError("unrecognized correction selector")
    corrections = tuple("legacy" if c == "none" else c for c in corrections)
    methods = schema_list("integrators")
    limiters = schema_list("limiters")
    reconstructions = set(re.findall(
        r'choice [^\n]+\.reconstruction" \[([^]]+)\]', schema
    ))
    if len(reconstructions) != 1:
        raise ValueError("unrecognized reconstruction selector")
    schemes = re.findall(r'"([^"]+)"', reconstructions.pop())
    if "muscl" not in schemes or "first-order" not in schemes:
        raise ValueError("re-audit correction prerequisites")
    speeds = ["legacy", *names(speed, "SpeedPolicy.name", "structure Route")]
    if len(speeds) != len(set(speeds)) or len(speeds) < 2:
        raise ValueError("unrecognized speed selector")
    planar = (root / "CaseFile/Planar.lean").read_text()
    indexed = (root / "CaseFile/Indexed.lean").read_text()
    physical = (root / "CFDLean/Exec/FV/Contracts/EulerBoundary/PhysicalCase.lean").read_text()
    runtime = (root / "FV2Main.lean").read_text()
    for source, anchors in [
        (planar, ('["periodic-2d"]', '["kind", "cells", "shear"]')),
        (indexed, ('["indexed-2d"]', "def copyOwner", '"fixed"', '"dt"')),
        (physical, ('fitSize 4 records.cells', '"bounded-1d"', '"fixed"', '"dt"')),
        (runtime, ('indexedEulerRun', 'periodicRun')),
        (schema, ('["rusanov", "hll"]', 'flux selection is only available for Burgers',
                  '["fixed", "adaptive"]', 'steps is only allowed with the fixed policy',
                  '.finalTime', '.eulerCheck')),
    ]:
        if any(anchor not in source for anchor in anchors):
            raise ValueError(f"baseline provider requires re-audit: {anchors}")
    # High-order and physical routes share the numerical operator. A
    # shape that needs a new nonstructured reconstruction is a future
    # provider even if the historical decoder accepts the first order.
    line = tuple(sorted({r["branch"] for r in historical if r["geometry"] == "bounded-1d"}))
    quad = tuple(sorted({r["branch"] for r in historical if r["geometry"] == "indexed-2d"}))
    geometries = {
        "periodic-line": ("segment", ("periodic",)),
        "periodic-line-equal-widths": ("segment", ("periodic",)),
        "periodic-line-graded": ("segment", ("periodic",)),
        "periodic-cartesian": ("rectangle", ("periodic",)),
        "periodic-sheared": ("sheared-quad", ("periodic",)),
        "indexed-copy-owner-rectangular": ("rectangle", ("copy-owner",)),
        "indexed-copy-owner-sheared": ("sheared-quad", ("copy-owner",)),
        "indexed-copy-owner-triangular": ("triangle", ("copy-owner",)),
        "indexed-copy-owner-nonaffine": ("nonaffine-polygon", ("copy-owner",)),
        "indexed-copy-owner-mixed": ("mixed-polygon", ("copy-owner",)),
        "bounded-1d": ("segment", line),
        "bounded-1d-graded": ("segment", line),
        "indexed-rectangular": ("rectangle", quad),
        "indexed-sheared": ("sheared-quad", quad),
        "indexed-triangular": ("triangle", quad),
        "indexed-nonaffine": ("nonaffine-polygon", quad),
        "indexed-mixed": ("mixed-polygon", quad),
    }
    times = ("cfl-fixed-steps", "cfl-fixed-final", "cfl-adaptive-final", "fixed-dt")

    keys = set()
    for geometry, (shape, branches) in geometries.items():
        for branch, scheme, policy, method, schedule in product(
            branches, schemes, speeds, methods, times
        ):
            choices = limiters if scheme == "muscl" else ("na",)
            # With first-order traces radial scaling is the identity and
            # blending has no high-order transfer. Count the baseline once.
            applicable = ("legacy",) if scheme == "first-order" else corrections
            for limiter, correction in product(choices, applicable):
                keys.add(".".join(("euler", geometry, shape, branch, "rusanov", scheme,
                                  limiter, correction, policy, method, schedule, "f9-stage-v1")))
    return keys


def unaccounted(expected, declared, checked):
    """Report gaps against independent expectations even when the two lists agree."""
    return {
        label: sorted(expected - ids)
        for label, ids in (("coverage", declared), ("checks", checked))
        if expected - ids
    }


def historical_evidence_keys(root):
    """Fixed evidence routes inherited from the accepted decoder/driver bindings."""
    baseline = derive(root)["f8_selector_cases"]
    for row in baseline:
        yield (".".join(("f8-v1", row["id"])), "available", ())
    for geometry, method, speed in product(
        ("periodic-line", "periodic-cartesian"), ("fe", "ssprk3"), ("endpoints", "wave-bound", "greedy")
    ):
        yield (f"f7-v1.{geometry}.{method}.{speed}", "available", ())
    for geometry, method in product(
        ("periodic-line", "periodic-cartesian"), ("first-order", "muscl-vanleer", "weno-js5")
    ):
        for evidence in ("f6-segments", "md64"):
            yield (f"{evidence}.{geometry}.{method}.ssprk3", "available", ())
    for evidence in ("f8-v1", "f7-v1", "f6-segments", "md64"):
        yield (f"{evidence}.f9-stage-v1", "premise-violated", ("wrong-replay-contract",))


# Independent contract obligations. The user-facing matrix is checked
# against this catalog before it can assign a key to an installed check.
REQUIRED_CONTROLS = {
    "always": {"realized-transfer", "stage-clock", "changed-trace-word"},
    "reconstruction:muscl": {"mean-and-face-polynomial", "effective-slope", "insufficient-stencil"},
    "reconstruction:weno-js5": {"mean-and-face-polynomial", "interior-sample", "bad-moment", "insufficient-stencil"},
    "correction:epo": {"active-radial-factor", "mean-over-budget"},
    "correction:check": {"raw-euler-check-refuses", "historic-check-word-parity"},
    "correction:blend": {"shared-face-factor", "simultaneous-cell-budget"},
    "correction:blend-reconstruction": set(["shared-face-factor", "reconstruction-moment-budget", "paired-entropy-transfer", "actual-probe-prefix", "rounded-tableau-ledger"]),
}

REQUIRED_CLAIMS = {
    "always": {"F9-FACE", "F9-TIME", "F9-REPLAY"},
    "reconstruction:muscl": {"F9-STENCIL", "F9-QUADRATURE"},
    "reconstruction:weno-js5": {"F9-STENCIL", "F9-QUADRATURE"},
    "correction:epo": {"F9-RADIAL"},
    "correction:check": {"F9-QUADRATURE", "F9-REPLAY"},
    "correction:blend": {"F9-BLEND"},
    "correction:blend-reconstruction": set(["F9-BLEND-RECON-BUDGET", "F9-BLEND-RECON-FE", "F9-BLEND-RECON-SSP", "F9-BLEND-RECON-NATIVE"]),
}


def boundary_contracts(root):
    boundary = root / "CFDLean/Exec/FV/Contracts/EulerBoundary"
    semantics = (boundary / "BoundaryExecution.lean").read_text()
    open_boundary = (boundary / "Open.lean").read_text()
    if "def boundaryTransfer " in semantics:
        transfer = semantics.split("def boundaryTransfer ", 1)[1].split("def realizedTransfer ", 1)[0]
        patterns = (
            r"\.slipWall \.pressure => \.prescribed \(pack \(pressureWall ",
            r"\.slipWall \.reflectedRusanov \| \.symmetry =>\s+\.prescribed \(pack \(reflectedWall ",
            r"\.openBoundary data => \.prescribed \(pack \(openTransfer ",
            r"\.farField w => \.exterior \(pack \(w.conserved ",
        )
    else:
        transfer = semantics.split("def realizedTransfer ", 1)[1].split("private def boundaryEndpoint ", 1)[0]
        patterns = (
            r"\.slipWall \.pressure => pack \(pressureWall ",
            r"\.slipWall \.reflectedRusanov \| \.symmetry => pack \(reflectedWall ",
            r"\.openBoundary data => pack \(openTransfer ",
            r"\.farField w => fixedRusanov .*pack \(w.conserved ",
        )
    for pattern in patterns:
        if not re.search(pattern, transfer):
            raise ValueError(f"boundary transfer requires re-audit: {pattern}")
    if "copy-owner" in names(semantics, "ResolvedBoundary.name", "def ResolvedBoundary.reflected"):
        if not re.search(r"\.copyOwner => \.exterior owner", transfer):
            raise ValueError("copy-owner must supply the actual owner state to the selected transfer")
    historical = set(physical_v1_branches((boundary / "PhysicalCase.lean").read_text(),
                                          semantics, open_boundary))
    laws = {
        "slip-wall-pressure": "direct-pressure",
        "slip-wall-reflected": "direct-reflected-rusanov-pressure",
        "symmetry": "direct-reflected-rusanov-pressure",
        "subsonic-inflow": "direct-open-inflow",
        "supersonic-inflow": "direct-open-inflow",
        "subsonic-outflow": "direct-open-momentum-pressure",
        "supersonic-outflow": "direct-owner-outflow",
        "far-field": "prescribed-exterior-state",
    }
    if set(laws) != historical:
        raise ValueError("unclassified source boundary branch")
    return {"periodic": "oriented-interior-pair", "copy-owner": "owner-exterior-state", **laws}


REFUSALS = {
    "F9-REFUSE-LIMITER": {"weno-with-muscl-limiter", "first-order-with-muscl-limiter",
                          "first-order-with-correction"},
    "F9-STENCIL": {"periodic-wrap-at-patch", "insufficient-stencil", "missing-moment-witness",
                   "invalid-affine-chart"},
    "F9-FACE": {"invalid-wave-domain", "sonic-or-stagnant-open", "nonpositive-reflected-pressure",
                 "outlet-pressure-in-energy", "changed-coefficient"},
    "F9-TIME": {"adaptive-step-count", "changed-stage-time", "stage-cfl-exceeded"},
    "F9-REPLAY": {"wrong-branch", "wrong-binary", "wrong-mesh", "unknown-fallback",
                   "physical-v2-without-stage-evidence", "historical-v1-with-f9-selection"},
    "F9-BLEND": {"mismatched-shared-factor", "simultaneous-overdraw"},
    "F9-RADIAL": {"mean-over-budget", "altered-interior-sample", "altered-coefficient"},
    "F9-WINDOW": {"historical-window-on-f9-path"},
}


def periodic_line_provider_groups(root):
    schema = (root / "CaseFile/Schema.lean").read_text()
    mesh = (root / "CaseFile/Mesh.lean").read_text()
    driver = (root / "FVMain.lean").read_text()
    grading = schema.split("inductive Grading\n", 1)[1].split("\ninductive ", 1)[0]
    constructors = set(re.findall(r"^  \| (\w+)", grading, re.M))
    decoder = schema.split("def decodeGrading ", 1)[1].split("\ndef ", 1)[0]
    choices, = re.findall(r'choice [^\n]*\.kind" \[([^]]+)\]', decoder)
    spellings = set(re.findall(r'"([^"]+)"', choices))
    resolution = mesh.split("def resolveMesh ", 1)[1].split("\nend ", 1)[0]
    providers = set(re.findall(r"^  \| \.(\w+)", resolution, re.M))
    dispatch = driver.split("match c.grading with", 1)[1].split("\n  let meshKind", 1)[0]
    routes = dict(re.findall(r'^    \| \.(\w+)[^\n]*=> \(\.(\w+) [^,]+, "\1"\)$', dispatch, re.M))
    if not constructors == spellings == providers == routes.keys():
        raise ValueError("grading decoder, resolver and driver differ from the independent obligations")
    explicit = sorted(name for name, route in routes.items() if route == "explicit")
    if routes.get("uniform") != "uniform" or explicit != ["geometric", "map", "widths"]:
        raise ValueError("re-audit equal-width and graded producer capabilities")
    return {"periodic-line": ["uniform"], "periodic-line-equal-widths": explicit, "periodic-line-graded": explicit}


def periodic_line_provider_profiles(root):
    ho = root / "CFDLean/Exec/FV/Contracts/EulerHO"
    options = (ho / "Options.lean").read_text()
    driver = (ho / "Driver.lean").read_text()
    cli = (root / "FVMain.lean").read_text()
    if any(token not in driver for token in (
        "let profile := if profile == .stage then selected else profile",
        "let profile := requestedStageProfile config",
        'if profile == .spatial && (dimension != 2 || !(json.getObjVal? "boundary_condition").isOk)',
        "runPeriodic readPlanar dimension json gauss profile expansion",
    )) or any(token not in cli for token in ("F9Driver.generate 1", "F9Driver.command 1")):
        raise ValueError("re-audit periodic line capture and replay profiles")
    body = options.split("def StageProfile.evidence ", 1)[1].split("\ndef StageProfile.diskLimit ", 1)[0]
    profiles = dict(re.findall(r'^  \| \.(\w+) => "([^"]+)"$', body, re.M))
    if (set(profiles) != {"stage", "compact", "spatial"}
            or "else if evidence == some StageProfile.compact.evidence then .compact" not in options):
        raise ValueError("re-audit the periodic line profile selector")
    return profiles["stage"], profiles["compact"]


def periodic_line_provider_keys(root):
    groups = periodic_line_provider_groups(root)
    profiles = periodic_line_provider_profiles(root)
    method_groups = {(parts[1], parts[5]) for key in proposed_keys(root)
                     for parts in (key.split("."),) if parts[1] in groups}
    return {f"{geometry}.{provider}.{method}.{profile}" for geometry, method in method_groups
            for provider, profile in product(groups[geometry], profiles)}


def periodic_line_provider_gaps(root, declared, observed):
    return unaccounted(periodic_line_provider_keys(root), declared, observed)


def validate_catalog(root, matrix):
    if matrix.get("periodic_line_provider_groups") != periodic_line_provider_groups(root):
        raise ValueError("periodic-line provider groups differ from the independent obligations")
    required = {tag: set(row["controls"]) for tag, row in matrix["required"].items()}
    claims = {tag: set(row["claims"]) for tag, row in matrix["required"].items()}
    refused = {claim: set(controls) for claim, controls in matrix["refusals"].items()}
    if required != REQUIRED_CONTROLS or claims != REQUIRED_CLAIMS:
        raise ValueError("coverage rules differ from the independent obligations")
    if refused != REFUSALS:
        raise ValueError("refusal controls differ from the independent obligations")
    if matrix["boundary_contracts"] != boundary_contracts(root):
        raise ValueError("boundary semantics differ from the independent obligations")


def refusal_keys(root):
    schema = (root / "CaseFile/Schema.lean").read_text()
    spellings, = re.findall(r'^def limiters : List String := \[([^]]+)\]', schema, re.M)
    for result, controls in REFUSALS.items():
        for control in sorted(controls):
            modes = ("na",)
            if control in {"weno-with-muscl-limiter", "first-order-with-muscl-limiter"}:
                modes = re.findall(r'"([^"]+)"', spellings)
            elif control == "first-order-with-correction":
                decoder = (root/"CFDLean/Exec/FV/Contracts/EulerHO/Options.lean").read_text()
                modes = tuple(name for name in names(decoder,"Correction.name","structure Scheme") if name!="none")
            elif control == "physical-v2-without-stage-evidence":
                modes = ("first-order", "muscl", "weno-js5")
            for mode in modes:
                yield (f"f9-stage-v1.{control}.{mode}", result, control)


def classified(root, matrix):
    """Expand group obligations using audited axes, independently of coverage rows."""
    validate_catalog(root, matrix)
    fields = matrix["key_fields"]
    required = matrix["required"]
    branches = matrix["boundary_contracts"]
    seen_tags = {"always"}
    for key in sorted(proposed_keys(root)):
        configuration = dict(zip(fields, key.split("."), strict=True))
        boundary = branches[configuration["branch"]]
        tags = {"always", *(f"{dimension}:{value}" for dimension, value in configuration.items())}
        selected = sorted(tags & required.keys())
        seen_tags.update(selected)
        claims = sorted({claim for tag in selected for claim in required[tag]["claims"]})
        controls = sorted({control for tag in selected for control in required[tag]["controls"]})
        disposition = "adapter-missing"
        prerequisite = None
        if configuration["shape"] in {"triangle", "nonaffine-polygon", "mixed-polygon"}:
            if configuration["reconstruction"] == "first-order":
                claims.extend(("F9-INDEXED-POLYGON-GEOMETRY", "F9-INDEXED-FIRST-TRACE"))
            else:
                disposition = "prerequisite"
                prerequisite = "F12"
                controls.append("reject-unavailable-geometry-provider")
        yield {"id": key, "disposition": disposition, "prerequisite": prerequisite,
               "boundary": boundary, "claims": claims, "controls": controls}
    if set(required) - seen_tags:
        raise ValueError(f"unmatched coverage rules: {set(required) - seen_tags}")
    for key, disposition, controls in historical_evidence_keys(root):
        yield {"id": key, "disposition": disposition, "claims": ["F9-REPLAY"], "controls": controls}
    for key, claim, control in refusal_keys(root):
        yield {"id": key, "disposition": "premise-violated", "claims": [claim], "controls": [control]}


def coverage_gaps(root, positive_checks, refusal_checks, declared):
    """Compare independently expanded provider obligations to separately supplied sets."""
    expected = proposed_keys(root)
    expected.update(key for key, _, _ in historical_evidence_keys(root))
    expected.update(key for key, _, _ in refusal_keys(root))
    required_refusals = {key for key, _, _ in refusal_keys(root)}
    required_refusals.update(key for key, level, _ in historical_evidence_keys(root) if level == "premise-violated")
    return unaccounted(expected, declared, positive_checks | refusal_checks) | {
        "refusal_checks": sorted(required_refusals - refusal_checks)
    }


if __name__ == "__main__":
    root = Path(sys.argv[1])
    if sys.argv[2:] == ["--periodic-line-provider-keys"]:
        payload = sorted(periodic_line_provider_keys(root))
    elif sys.argv[2:] == ["--proposal-keys"]:
        payload = sorted(proposed_keys(root))
    elif sys.argv[2:] == ["--classify"]:
        path = root / "specifications/CONTRACTS-FV-EULER-HO-matrix.json"
        payload = list(classified(root, json.loads(path.read_text())))
    else:
        payload = derive(root)
    print(json.dumps(payload, indent=2))
