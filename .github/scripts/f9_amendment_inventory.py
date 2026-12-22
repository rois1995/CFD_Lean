"""Derive applicable F9 amendment obligations directly from stage capabilities."""

import json
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path

from f9_baseline_inventory import unaccounted
from f9_compiled_amendment_routes import installed_rows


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
    affine = {base: set() for base in ("rectangular", "sheared")}
    blend = set()
    for axes in installed_rows(root):
        _, geometry, shape, _, _, _, _, correction, *_ = axes
        profiles = set(profile_keys(axes))
        if shape in TENSOR_SHAPES and geometry.startswith("indexed-"):
            base = "rectangular" if shape == "rectangle" else "sheared"
            affine[base].update(profiles)
        if correction == "blend-reconstruction" and shape in {*TENSOR_SHAPES, "segment"}:
            blend.update(profiles)
    affine_keys = {variant+"|"+selector for base, variant in variant_classes() for selector in affine[base]}
    return affine_keys, blend



def declared_execution_rows(root):
    from f9_baseline_inventory import classified

    matrix = json.loads((root/"specifications/CONTRACTS-FV-EULER-HO-matrix.json").read_bytes())
    for row in classified(root,matrix):
        if row["disposition"] != "adapter-missing":
            continue
        model,geo,shape,branch,flux,method,limiter,correction,speed,table,schedule,profile = row["id"].split(".")
        if shape not in {*TENSOR_SHAPES, "segment"}:
            continue
        yield row["id"]
        if method!="first-order":
            yield row["id"].removesuffix(profile) + "f9-stage-compact-v1"
        if geo in ("indexed-rectangular","indexed-sheared") and table=="fe" and schedule=="fixed-dt":
            yield row["id"].removesuffix(profile) + "f9-spatial-v1"


def campaign_keys(root,family):
    declared = set(declared_execution_rows(root))
    if family=="affine":
        return {variant+"|"+key for base,variant in variant_classes()
                for key in declared
                if key.split(".")[1] in (f"indexed-{base}",f"indexed-copy-owner-{base}")
                and (key.split(".")[5]!="first-order" or key.endswith(".f9-spatial-v1"))}
    return {key for key in declared if ".blend-reconstruction." in key
            or family=="installed" and key.endswith(".f9-stage-v1") and
              key.split(".")[5]!="first-order" and not key.split(".")[1].startswith("periodic-")}

def check_affine_compact_partition(root):
    from f9_affine_campaign import rows_from_keys
    from f9_batch_plan import obligations

    ordinary = {key for key in campaign_keys(root, "affine") if key.endswith("."+PROFILES[1])}
    blocks = [row for _, variant in variant_classes() for row in obligations(root, "affine", variant)]
    keys = [key for _, group in blocks for key in group]
    if set(keys) != ordinary or len(keys) != len(ordinary):
        raise ValueError("compact batch does not assign every ordinary affine key exactly once")
    recipes = [tuple(recipe[1:]) for recipe, _ in blocks]
    ordinary_rows = list(rows_from_keys(ordinary))
    if (len(recipes) != len(set(recipes)) or len(ordinary_rows) != len(set(ordinary_rows))
            or set(recipes) != set(ordinary_rows)):
        raise ValueError("compact batch and ordinary affine recipes differ")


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
    parser.add_argument("--family",choices=("affine","blend","installed"),required=True)
    args = parser.parse_args()
    print(json.dumps(sorted(campaign_keys(args.root,args.family))))
