"""Resolve a normalized batch selector to one repeatable installed case recipe."""

from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

from census import KIND,census


FAMILY = {
    "periodic":"periodic","copy-owner":"copy-owner","far-field":"far-field",
    "slip-wall-pressure":"pressure","symmetry":"pressure","slip-wall-reflected":"reflected",
    "subsonic-inflow":"subsonic","subsonic-outflow":"subsonic",
    "supersonic-inflow":"supersonic","supersonic-outflow":"supersonic",
}


def recipe(family,key):
    if family in ("control","temporal"):
        return family,key
    annotations, selector = key.rsplit("|",1) if "|" in key else ("",key)
    model,geo,shape,branch,flux,order,limiter,correction,speed,time,schedule,profile = selector.split(".")
    assert model=="euler" and flux=="rusanov" and profile==KIND
    route = FAMILY[branch]
    if family.startswith("affine"):
        factory = "affine.build+noncontact_copy_owner" if route=="copy-owner" else "affine.build"
        return (factory,annotations,order,limiter,correction,speed,time,schedule,profile,route)
    if order=="first-order":
        base = ("first-order.stage_case",geo,speed,time,schedule,
                route if route not in ("copy-owner","periodic") else None)
    elif route=="periodic":
        base = ("periodic.stage_cases",geo,order,limiter,correction,speed,time,schedule)
    else:
        base = ("nominal.cases",geo,route,order,limiter,correction,speed,time,schedule)
    return (*base,"grading",annotations) if family=="producer" else base


if __name__ == "__main__":
    keys = sorted(census(Path(sys.argv[1])))
    groups,hashes = {},{}
    for family,key in keys:
        case = recipe(family,key)
        groups.setdefault(family,Counter())[case] += 1
        data = json.dumps([key,case],separators=(",",":"),ensure_ascii=True)+"\n"
        hashes.setdefault(family,hashlib.sha256()).update(data.encode())
    for name in sorted(groups):
        count=groups[name]
        print(f"{name}\t{sum(count.values())}\t{len(count)}\t{max(count.values())}\t{hashes[name].hexdigest()}")
