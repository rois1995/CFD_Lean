"""Derive applicable F9 amendment obligations directly from stage capabilities."""

from collections import Counter
from itertools import product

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
