"""Emit deterministic joint batch witness obligations from the exact F9 sources."""

from collections import Counter
import hashlib
from pathlib import Path
import sys

from f9_amendment_inventory import derive, members, variant_classes
from f9_baseline_inventory import periodic_line_provider_groups, proposed_keys
from f9_compiled_amendment_routes import installed_rows


KIND = "f9-stage-compact-v1"
POLYGONS = ("triangle","nonaffine-polygon","mixed-polygon")
ALIASES = {
    "periodic-line-equal-widths":("geometric-one","map-identity"),
    "periodic-line-graded":("geometric-graded","map-graded"),
    "bounded-1d":("widths-equal","geometric-one","map-identity"),
    "bounded-1d-graded":("geometric-graded","map-graded"),
}


def census(root):
    axes = list(installed_rows(root))
    for row in axes:
        yield "nominal", ".".join((*row[:-1],KIND))
    for key in proposed_keys(root):
        fields = key.split(".")
        if fields[2] in POLYGONS and fields[5]=="first-order":
            yield "nominal", ".".join((*fields[:-1],KIND))
    groups = periodic_line_provider_groups(root)
    assert groups["periodic-line-equal-widths"]==groups["periodic-line-graded"]==["geometric","map","widths"]
    bounded = {key.split(".")[1]:set() for key in members()}
    for key in members():
        fields = key.split(".")
        if fields[0]=="grading" and fields[1].startswith("bounded-") and fields[-1]==KIND:
            bounded[fields[1]].add(fields[2])
    assert bounded["bounded-1d"]=={"uniform",*ALIASES["bounded-1d"]}
    assert bounded["bounded-1d-graded"]=={"widths-graded",*ALIASES["bounded-1d-graded"]}
    for row in axes:
        for spelling in ALIASES.get(row[1],()):
            yield "producer",spelling+"|"+".".join((*row[:-1],KIND))
    affine,_ = derive(root)
    for key in affine:
        if key.endswith("."+KIND):
            yield "affine",key
    for base,variant in variant_classes():
        for row in axes:
            if row[1] in (f"indexed-{base}",f"indexed-copy-owner-{base}") and row[5]=="first-order":
                yield "affine-first-order",variant+"|"+".".join((*row[:-1],KIND))
    for family,binary in (("fv1d","1d"),("fv2d","2d")):
        for name in ("invariant-domain", "empty-fixed-cfl", "legacy-parity-fe-two-steps",
                     "ordinary-profile", "spatial-profile", "invalid-mixed-flags",
                     "wrong-dimension", "wrong-case", "wrong-executable", "altered-compact-parent",
                     "recipient-wrong-kind", "recipient-wrong-version", "recipient-wrong-status",
                     "recipient-wrong-identity", "recipient-delete-step", "recipient-extra-step",
                     "recipient-duplicate", "recipient-reorder", "recipient-shift-inner",
                     "recipient-step-digest", "recipient-rehashed-stage", "recipient-truncation",
                     "recipient-weak-negative", "recipient-weak-forged-exact",
                     "cap-input", "cap-step", "cap-total", "cap-envelope",
                     "interruption-before-commit", "interruption-after-commit", "write-failure"):
            yield "control",f"{binary}.{name}.{family}"
    for method in ("muscl","weno-js5"):
        for n in (32,64,128):
            yield "temporal",f"physical-time-far-field.{method}.ssprk3.{n}.{KIND}"


if __name__=="__main__":
    root=Path(sys.argv[1])
    rows=sorted(census(root))
    assert len(set(rows))==len(rows)
    counter=Counter(family for family,_ in rows)
    assert counter["nominal"]==78048 and counter["affine"]==345600
    for family in sorted(counter):
        keys=[key for f,key in rows if f==family]
        summary=hashlib.sha256(("".join(key+"\n" for key in keys)).encode()).hexdigest()
        print(f"{family}\t{len(keys)}\t{summary}")
