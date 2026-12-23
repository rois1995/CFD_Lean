"""Plan F9 compact installed cases from the independent native census."""

from collections import defaultdict
from functools import cache
import hashlib
import json
from pathlib import Path
import re
import sys


NOMINAL_MUSCL_FAMILIES = {"nominal-muscl": ".f9-stage-compact-v1", "nominal-muscl-stage": ".f9-stage-v1"}
PRODUCER_MUSCL_FAMILIES = {"producer-muscl": ".f9-stage-compact-v1", "producer-muscl-stage": ".f9-stage-v1"}
MUSCL_FAMILIES = NOMINAL_MUSCL_FAMILIES | PRODUCER_MUSCL_FAMILIES
REFUSAL_FAMILIES = {"nominal-refusal-compact": ".f9-stage-compact-v1",
                    "nominal-refusal-stage": ".f9-stage-v1"}
PAIR_FAMILIES = MUSCL_FAMILIES | REFUSAL_FAMILIES
SHARDS = {"nominal": 32, "producer": 64, "affine": 8, "affine-first-order": 8,
          "control": 1, "temporal": 1} | dict.fromkeys(PAIR_FAMILIES, 32) | dict.fromkeys(PRODUCER_MUSCL_FAMILIES, 64)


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


@cache
def nominal_partition(root):
    """Assign the paired cases once, with separate immutable retry tasks per role."""
    from f9_muscl_activity import ROLES, registry

    source = obligations(root, "nominal", "")
    registered = registry(root)
    compact = ".f9-stage-compact-v1"
    by_primary = {primary_selector(row["declared"]): key for key, row in registered.items()}
    plain, paired, compact_cases = [], [], set()
    for recipe, selectors in source:
        primary = primary_selector(selectors)
        if primary not in by_primary:
            plain.append({"recipe": recipe, "selectors": selectors})
            continue
        identity = by_primary[primary]
        record = registered[identity]
        assert set(selectors) <= set(record["declared"])
        compact_cases.add(identity)
        paired.append((identity, recipe, selectors))

    expected_compact = {key for key, row in registered.items() if row["declared"][0].endswith(compact)}
    expected_keys = {key for pair in expected_compact for key in registered[pair]["declared"]}
    compact_keys = [key for _, _, selectors in paired for key in selectors]
    if (compact_cases != expected_compact or set(compact_keys) != expected_keys
            or len(compact_keys) != len(expected_keys)):
        raise ValueError("compact MUSCL paired cases differ from the frozen assignment")
    stage = ".f9-stage-v1"
    compact_recipes = {primary_selector(keys): recipe for _, recipe, keys in paired}
    for identity, row in registered.items():
        keys = row["declared"]
        if keys[0].endswith(stage):
            primary = primary_selector(keys).removesuffix(stage)+compact
            paired.append((identity, compact_recipes[primary], keys))
    if len(paired) != len(registered):
        raise ValueError("missing or duplicate MUSCL pair assignment")

    return plain, [
        [{"recipe": recipe, "selectors": keys, "pair": identity, "role": role}
         for role in ROLES]
        for identity, recipe, keys in sorted(paired, key=lambda group: group[2])
    ]


@cache
def nominal_refusal_partition(root):
    from f9_amendment_inventory import campaign_keys
    from f9_refusal_witness import ROLES, TRANSFER_ROUNDING, registry, role_binding
    plain, activity_pairs = nominal_partition(root)
    from assignments import recipe
    compact = {tuple(group["selectors"]): group["recipe"] for group in plain}
    activity = {key for pair in activity_pairs for key in pair[0]["selectors"]}
    ordinary = campaign_keys(root, "installed")
    families = {suffix: name for name, suffix in REFUSAL_FAMILIES.items()}
    tasks = {family: [] for family in REFUSAL_FAMILIES}
    moved = set()
    def assignment_order(item):
        row = item[1]
        return row.get("cause") == TRANSFER_ROUNDING, "credited_keys" in row, row["keys"]

    for identity, entry in sorted(registry(root).items(), key=assignment_order):
        keys = entry["keys"]
        credited = entry.get("credited_keys", keys)
        family = families["."+entry["positive_case"]["evidence"]["kind"]]
        if not set(keys) <= ordinary or activity.intersection(keys) or moved.intersection(credited):
            raise ValueError("nominal refusal witness overlaps or escapes its native assignment")
        if entry["positive_case"]["evidence"]["kind"] == "f9-stage-compact-v1":
            factory = compact.pop(tuple(keys))
        else:
            primary = primary_selector(keys).removesuffix(".f9-stage-v1")
            factory = recipe("nominal", primary+".f9-stage-compact-v1")
        moved.update(credited)
        tasks[family].append([{"recipe": factory, "selectors": credited, "pair": identity, "role": role}
                              | role_binding(entry, role)
                              for role in ROLES])
    return [group for group in plain if tuple(group["selectors"]) in compact], tasks


def verified_pair_keys(groups, checked, roles=None, *, unique_selectors=False):
    """Credit only fully verified, independently assigned witness pairs."""
    if roles is None:
        from f9_muscl_activity import ROLES
        roles = ROLES

    paired = defaultdict(dict)
    for task in groups:
        assigned = paired[task["pair"]]
        role = task["role"]
        if role in assigned:
            raise ValueError("duplicate nominal witness role")
        assigned[role] = task
    keys = set()
    for assigned in paired.values():
        if set(assigned) != set(roles):
            raise ValueError("missing or foreign nominal witness role")
        left, right = (assigned[role] for role in roles)
        selectors = left["selectors"]
        if left["id"] == right["id"] or selectors != right["selectors"]:
            raise ValueError("nominal witness pair assignments disagree")
        if {left["id"], right["id"]} <= checked:
            if unique_selectors and keys.intersection(selectors):
                raise ValueError("nominal witness pair selector is credited more than once")
            keys.update(selectors)
    return keys


def primary_selector(selectors):
    # The boundary owner recipe is selected by the ingress, not an attached
    # symmetry or egress obligation. Other nominal groups have one selector.
    return next(key for key in selectors
                if key.split(".")[3] not in {"symmetry", "subsonic-outflow", "supersonic-outflow"})


@cache
def producer_pairs(root):
    from f9_muscl_activity import ROLES, producer_registry

    return {
        (row["recipe"], row["profile"]): [
            {"recipe": row["recipe"], "selectors": row["credited_selectors"],
             "validation_selectors": row["role_validation_selectors"], "pair": identity, "role": role}
            for role in ROLES
        ]
        for identity,row in producer_registry(root).items()
    }


def initial(root, base, head, tree, family, variant, slot):
    if any(not re.fullmatch(r"[a-f0-9]{40}", value) for value in (base,head,tree)):
        raise ValueError("B, H and T must be full hexadecimal identities")
    count = SHARDS[family]
    if not 0 <= slot < count:
        raise ValueError("slot outside frozen shard count")
    if family == "nominal":
        selected = nominal_refusal_partition(root)[0][slot::count]
    elif family in REFUSAL_FAMILIES:
        pairs = nominal_refusal_partition(root)[1][family]
        selected = [task for pair in pairs[slot::count] for task in pair]
    elif family in NOMINAL_MUSCL_FAMILIES:
        profile = NOMINAL_MUSCL_FAMILIES[family]
        pairs = [pair for pair in nominal_partition(root)[1] if pair[0]["selectors"][0].endswith(profile)]
        selected = [task for pair in pairs[slot::count] for task in pair]
    elif family in PRODUCER_MUSCL_FAMILIES or family == "producer":
        from f9_muscl_activity import producer_activity_recipe

        source = obligations(root,"producer",variant)[slot::count]
        if family == "producer":
            selected = [{"recipe": recipe, "selectors": keys}
                        for recipe,keys in source if not producer_activity_recipe(recipe)]
        else:
            profile = PRODUCER_MUSCL_FAMILIES[family].lstrip(".")
            pairs = producer_pairs(root)
            selected = [task for recipe,_ in source if producer_activity_recipe(recipe)
                        for task in pairs[recipe,profile]]
    else:
        selected = [{"recipe": case, "selectors": keys}
                    for case, keys in obligations(root,family,variant)[slot::count]]
    groups = [group | {"id": digest(group)} for group in selected]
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
