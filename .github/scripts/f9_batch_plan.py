"""Plan F9 compact installed cases from the independent native census."""

from collections import defaultdict
from functools import cache
import hashlib
import json
from pathlib import Path
import re
import sys


SHARDS = {"nominal": 32, "producer": 64, "affine": 8, "affine-first-order": 8,
          "control": 1, "temporal": 1}


def canonical(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=True, separators=(",",":")).encode()


def digest(value):
    return hashlib.sha256(canonical(value)).hexdigest()


def signed(body):
    return body | {"sha256": digest(body)}


@cache
def census_rows(root):
    sys.path.insert(0,str(root/"specifications/fixtures/f09/compact-batch"))
    try:
        from census import census
        return tuple(census(root))
    finally:
        sys.path.pop(0)


@cache
def obligations(root, family, variant):
    sys.path.insert(0,str(root/"specifications/fixtures/f09/compact-batch"))
    try:
        from assignments import recipe
    finally:
        sys.path.pop(0)
    if family.startswith("affine") != bool(variant):
        raise ValueError("the affine family requires exactly one variant")
    kinds = defaultdict(list)
    for name,key in census_rows(root):
        if name == family and (not variant or key.startswith(variant+"|")):
            kinds[recipe(family,key)].append(key)
    if not kinds:
        raise ValueError("the native census has no such family or variant")
    return tuple(sorted(((case, sorted(keys)) for case,keys in kinds.items()),key=lambda row: row[1]))


def initial(root, base, head, tree, family, variant, slot):
    if any(not re.fullmatch(r"[a-f0-9]{40}", value) for value in (base,head,tree)):
        raise ValueError("B, H and T must be full hexadecimal identities")
    count = SHARDS[family]
    if not 0 <= slot < count:
        raise ValueError("slot outside frozen shard count")
    groups = []
    for case,keys in obligations(root,family,variant)[slot::count]:
        group = {"recipe":case,"selectors":keys}
        groups.append(group | {"id":digest(group)})
    return signed(dict(schema_version=1, base=base, head=head, tree=tree, family=family,
                       variant=variant, slot=slot, groups=groups))


def retry(parent, completed, terminal):
    body = {key:value for key,value in parent.items() if key!="sha256"}
    if digest(body)!=parent.get("sha256"):
        raise ValueError("parent manifest digest mismatch")
    assigned = {group["id"] for group in body["groups"]}
    if completed & terminal or not (completed | terminal) <= assigned:
        raise ValueError("duplicate or unassigned group outcomes")
    remaining = [row for row in body["groups"] if row["id"] not in completed | terminal]
    if not remaining or body.get("side")=="singleton-retry":
        return []
    child = {key:value for key,value in body.items() if key not in {
        "groups","parent","root","remainder","side","depth"}}
    child.update(parent=parent["sha256"], root=body.get("root",parent["sha256"]),
                 remainder=digest(remaining), depth=body.get("depth",0)+1)
    if len(remaining)==1:
        return [signed(child | {"side":"singleton-retry","groups":remaining})]
    middle = len(remaining)//2
    return [signed(child | {"side":side,"groups":groups})
            for side,groups in (("left",remaining[:middle]),("right",remaining[middle:]))]


if __name__=="__main__":
    root,b,h,t,family,variant,slot = sys.argv[1:]
    print(canonical(initial(Path(root).resolve(),b,h,t,family,variant,int(slot))).decode())
