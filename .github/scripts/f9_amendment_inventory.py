"""Derive applicable F9 amendment obligations directly from stage capabilities."""

import json
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path

from f9_baseline_inventory import proposed_keys, unaccounted


PROFILES = ("f9-stage-v1", "f9-stage-compact-v1", "f9-spatial-v1")
TENSOR_SHAPES = {"rectangle", "sheared-quad"}
PHYSICAL_TENSORS = {"indexed-rectangular", "indexed-sheared"}


def variant_classes():
    for base, spacing, frame, cycle in product(
        ("rectangular", "sheared"), ("uniform", "graded"),
        ("identity", "quarter-turn", "oblique"), ("ordered", "cyclic"),
    ):
        if (frame, cycle) != ("identity", "ordered"):
            yield base, ".".join((base, spacing, frame, cycle))


def profile_keys(axes):
    _, geometry, _, branch, _, method, _, _, _, integrator, schedule, _ = axes
    if method != "first-order":
        for profile in PROFILES[:2]:
            yield ".".join([*axes[:-1], profile])
    if geometry in PHYSICAL_TENSORS and branch != "copy-owner" and integrator == "fe" and schedule == "fixed-dt":
        yield ".".join([*axes[:-1], PROFILES[2]])


def derive(root):
    decoder = (root/"CFDLean/Exec/FV/Contracts/EulerHO/Options.lean").read_text()
    run = (root/"CFDLean/Exec/FV/Contracts/EulerHO/PhysicalRun.lean").read_text()
    for path, anchor in ((decoder, "decodeTensorStageHeader"), (decoder, "blend-reconstruction"),
                         (run, "prepareReconstructionBlendStage"), (run, "PhysicalSites.indexedMidpoint")):
        if anchor not in path:
            raise ValueError(f"F9 amendment applicability changed at {anchor}")
    affine = {base: set() for base in ("rectangular", "sheared")}
    blend = set()
    for key in proposed_keys(root):
        axes = key.split(".")
        _, geometry, shape, _, _, _, _, correction, *_ = axes
        profiles = set(profile_keys(axes))
        if shape in TENSOR_SHAPES and geometry.startswith("indexed-"):
            base = "rectangular" if shape == "rectangle" else "sheared"
            affine[base].update(profiles)
        if correction == "blend-reconstruction" and shape in {*TENSOR_SHAPES, "segment"}:
            blend.update(profiles)
    affine_keys = {variant+"|"+selector for base, variant in variant_classes() for selector in affine[base]}
    return affine_keys, blend


def members():
    spellings = {
        "periodic-line": ("uniform",),
        "periodic-line-equal-widths": ("widths-equal","geometric-one","map-identity"),
        "periodic-line-graded": ("widths-graded","geometric-graded","map-graded"),
        "bounded-1d": ("uniform","widths-equal","geometric-one","map-identity"),
        "bounded-1d-graded": ("widths-graded","geometric-graded","map-graded"),
    }
    for geometry, variants in spellings.items():
        for variant, profile in product(variants,PROFILES[:2]):
            yield f"grading.{geometry}.{variant}.{profile}"
    regimes = ("subsonic-inflow","supersonic-inflow","subsonic-outflow","supersonic-outflow")
    for geometry, low, high in product(("bounded-1d","indexed-rectangular","indexed-sheared"),regimes,regimes):
        for profile in PROFILES[:2 if geometry=="bounded-1d" else 3]:
            yield f"regime.{geometry}.{low}.{high}.{profile}"
    for provider,reason in product(("line","rectangle","shear"),("stagnant-open","sonic-open")):
        for profile in PROFILES[:2 if provider=="line" else 3]:
            yield f"high-only.{provider}.{reason}.{profile}"


def refusal_keys():
    geometries = ("bounded-1d","indexed-rectangular","indexed-sheared")
    for geometry, trigger, profile in product(
        geometries, ("missing-high-only-inflow-data","fatal-after-recoverable"), PROFILES,
    ):
        if geometry=="bounded-1d" and profile==PROFILES[2]:
            continue
        calls = ("visit",) if profile==PROFILES[2] else ("visit","planning")
        for call in calls:
            yield ".".join(("refusal",trigger,geometry,call,profile))
    for geometry,profile in product(geometries[1:], PROFILES):
        yield ".".join(("refusal","mixed-node-gauss",geometry,"visit",profile))


def amendment_coverage(root, declared, observed):
    affine, blend = derive(root)
    return {
        family: {
            "profile_counts": dict(Counter(key.rsplit(".", 1)[1] for key in expected)),
            **unaccounted(expected, declared.get(family, set()), observed.get(family, set())),
            "unexpected": sorted(observed.get(family, set()) - expected),
        }
        for family, expected in (("affine", affine), ("blend", blend))
    }


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("root",type=Path)
    parser.add_argument("--family",choices=("affine","blend"),required=True)
    args = parser.parse_args()
    affine, blend = derive(args.root)
    print(json.dumps(sorted(affine if args.family=="affine" else blend)))
