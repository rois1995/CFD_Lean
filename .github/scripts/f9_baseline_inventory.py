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

    branch_names = (
        names(resolved, "ResolvedBoundary.name", "def ResolvedBoundary.reflected")
        + names(open_boundary, "OpenData.name", "def dotArea")
    )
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
    geometries = {
        "periodic-line": ("periodic",),
        "periodic-line-equal-widths": ("periodic",),
        "periodic-line-graded": ("periodic",),
        "periodic-cartesian": ("periodic",),
        # Planar.decode2 exposes shear for other models; that route supplies
        # geometry to audit for Euler independently of its current gate.
        "periodic-sheared": ("periodic",),
        "indexed-copy-owner": ("copy-owner",),
        "bounded-1d": tuple(sorted({r["branch"] for r in historical if r["geometry"] == "bounded-1d"})),
        "bounded-1d-graded": tuple(sorted({r["branch"] for r in historical if r["geometry"] == "bounded-1d"})),
        "indexed-rectangular": tuple(sorted({r["branch"] for r in historical if r["geometry"] == "indexed-2d"})),
        "indexed-sheared": tuple(sorted({r["branch"] for r in historical if r["geometry"] == "indexed-2d"})),
    }
    # Schema.decodeTime supports the three CFL schedules. decodePhysical
    # additionally supplies its prescribed step, also present in indexed.
    times = ("cfl-fixed-steps", "cfl-fixed-final", "cfl-adaptive-final")
    keys = set()
    for geometry, branches in geometries.items():
        fixed_dt = geometry.startswith(("bounded", "indexed"))
        for branch, scheme, policy, method, schedule in product(
            branches, schemes, speeds, methods, (*times, "fixed-dt") if fixed_dt else times
        ):
            choices = limiters if scheme == "muscl" else ("na",)
            # With first-order traces radial scaling is the identity and
            # blending has no high-order transfer. Count the baseline once.
            corrections = ("legacy",) if scheme == "first-order" else ("epo", "blend", "check", "legacy")
            for limiter, correction in product(choices, corrections):
                keys.add(".".join(("euler", geometry, branch, "rusanov", scheme,
                                  limiter, correction, policy, method, schedule)))
    return keys


def unaccounted(expected, declared, checked):
    """Report gaps against independent expectations even when the two lists agree."""
    return {
        label: sorted(expected - ids)
        for label, ids in (("coverage", declared), ("checks", checked))
        if expected - ids
    }


def classified(root, matrix):
    """Expand group obligations using the audited axes, not a declared ID list."""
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
        yield {"id": key, "disposition": matrix["default_disposition"], "boundary": boundary,
               "claims": claims, "controls": controls}
    if set(required) - seen_tags:
        raise ValueError(f"unmatched coverage rules: {set(required) - seen_tags}")


if __name__ == "__main__":
    root = Path(sys.argv[1])
    if sys.argv[2:] == ["--proposal-keys"]:
        payload = sorted(proposed_keys(root))
    elif sys.argv[2:] == ["--classify"]:
        path = root / "specifications/CONTRACTS-FV-EULER-HO-matrix.json"
        payload = list(classified(root, json.loads(path.read_text())))
    else:
        payload = derive(root)
    print(json.dumps(payload, indent=2))
