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

    def names(source, start, end):
        body = source.split(f"def {start} ", 1)[1].split(f"def {end} ", 1)[0]
        return re.findall(r'^  \| .* => "([^"]+)"$', body, re.M)

    branch_names = (
        names(resolved, "ResolvedBoundary.name", "ResolvedBoundary.reflected")
        + names(open_boundary, "OpenData.name", "dotArea")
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


def unaccounted(expected, declared, checked):
    """Report gaps against independent expectations even when the two lists agree."""
    return {
        label: sorted(expected - ids)
        for label, ids in (("coverage", declared), ("checks", checked))
        if expected - ids
    }


if __name__ == "__main__":
    print(json.dumps(derive(Path(sys.argv[1])), indent=2))
