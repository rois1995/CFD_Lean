"""Reconcile the independently rechecked Actions checkpoint indices."""

from argparse import ArgumentParser
from collections import defaultdict
import json
from pathlib import Path
import re
import sys

from f9_amendment_inventory import variant_classes
from f9_batch_metadata import artifacts_by_id, published_checkpoints
from f9_batch_plan import PAIR_FAMILIES, REFUSAL_FAMILIES, SHARDS, canonical, initial, retry, verified_pair_keys


def roots(root, identity):
    for family in ("nominal", *PAIR_FAMILIES, "producer", "affine", "affine-first-order"):
        variants = [variant for _,variant in variant_classes()] if family.startswith("affine") else [""]
        for variant in sorted(variants):
            for slot in range(SHARDS[family]):
                yield initial(root,*identity,family,variant,slot)


def records(directory, artifacts):
    uploads = defaultdict(dict)
    seen = {}
    for path in sorted(directory.rglob("index.json")):
        for index in json.loads(path.read_bytes()):
            identity = index["manifest_sha256"]
            if not re.fullmatch(r"[a-f0-9]{64}",identity):
                raise ValueError(f"{path}: invalid manifest identity")
            uploads[identity]
            for entry in index["uploads"]:
                artifact = artifacts[entry["id"]]
                if (artifact["name"]!=entry["name"] or artifact["expired"]
                        or not re.fullmatch(r"[a-f0-9]{64}",entry["envelope_sha256"])):
                    raise ValueError(f"{path}: inconsistent actual artifact identity")
                if seen.setdefault(entry["id"],entry)!=entry:
                    raise ValueError(f"{path}: independent audits disagree on the same uploaded bytes")
                signature = re.fullmatch(rf"f9-batch-{identity}-(\d+)-a\d+",entry["name"])
                if signature is None:
                    raise ValueError(f"{path}: artifact belongs to a different checkpoint")
                checkpoint = int(signature[1])
                prior = uploads[identity].setdefault(checkpoint,entry["result"])
                if prior!=entry["result"]:
                    raise ValueError(f"{path}: conflicting results from repeated checkpoint")
    published = published_checkpoints(artifacts)
    if published != seen.keys():
        raise ValueError(f"{len(published-seen.keys())} published checkpoints lack independent recheck evidence")
    return uploads


def verified(manifest, uploads, role_controls=None):
    checked,terminal = set(),set()
    for number,result in sorted(uploads.items()):
        assigned = manifest["groups"][number*16:(number+1)*16]
        outcomes = result["committed"].keys() | set(result["terminal"])
        if not assigned or not outcomes:
            raise ValueError("checkpoint has no assigned or executed cases")
        if (result["committed"].keys() & set(result["terminal"])
                or outcomes != {group["id"] for group in assigned[:len(outcomes)]}
                or outcomes & (checked | terminal)):
            raise ValueError("checkpoint has duplicate, missing, or foreign group outcomes")
        for group in assigned:
            if group["id"] in result["committed"]:
                record = result["committed"][group["id"]]
                if manifest.get("family") in REFUSAL_FAMILIES:
                    if set(record) != {"selectors", "controls"}:
                        raise ValueError("invalid nominal refusal witness control receipt")
                    controls = record["controls"]
                    negative = ["mean-over-budget"] if "mean_budget_diagnosis_sha256" in group else []
                    if (not isinstance(controls,list) or controls != sorted(set(controls))
                            or (not controls if group["role"] == "positive" else controls != negative)):
                        raise ValueError("invalid controls for nominal refusal witness role")
                    if role_controls is not None:
                        role_controls[group["id"]] = controls
                    record = record["selectors"]
                if record != group["selectors"]:
                    raise ValueError("downloaded checkpoint credited a different selector")
                checked.add(group["id"])
        terminal.update(result["terminal"])
    return checked,terminal


def reconcile(root, identity, uploads, retries, affine_coverage=None, muscl_coverage=None):
    seen = set()
    counts = defaultdict(int)
    open_count = defaultdict(int)
    terminal_count = defaultdict(int)
    paired_keys = defaultdict(set)

    def visit(manifest, role_controls):
        identity = manifest["sha256"]
        if identity in seen:
            raise ValueError("duplicate assignment identity")
        seen.add(identity)
        checked,terminal = verified(manifest,uploads.get(identity,{}),role_controls)
        children = retry(manifest,checked,terminal)
        for child in children:
            if child["sha256"] in uploads:
                passed,failed = visit(child,role_controls)
                checked.update(passed)
                terminal.update(failed)
            else:
                (retries/f"{child['sha256']}.json").write_bytes(canonical(child)+b"\n")
        return checked,terminal

    for manifest in roots(root,identity):
        role_controls = {}
        checked,terminal = visit(manifest,role_controls)
        family = manifest["family"]
        output = {"affine": affine_coverage}.get(family)
        if family in PAIR_FAMILIES:
            output = muscl_coverage
        if output is not None:
            assigned = {group["id"] for group in manifest["groups"]}
            output[manifest["sha256"]] = {
                "checked": sorted(checked), "open": sorted(assigned - checked - terminal),
                "terminal": sorted(terminal),
            }
            if family in REFUSAL_FAMILIES:
                output[manifest["sha256"]]["controls"] = role_controls
        open_count[family] += len(manifest["groups"]) - len(checked)
        terminal_count[family] += len(terminal)
        if family in PAIR_FAMILIES:
            roles = None
            if family in REFUSAL_FAMILIES:
                from f9_refusal_witness import ROLES
                roles = ROLES
            paired_keys[family].update(verified_pair_keys(manifest["groups"], checked, roles, unique_selectors=roles is not None))
        else:
            counts[family] += sum(len(group["selectors"]) for group in manifest["groups"] if group["id"] in checked)
    counts.update({family: len(keys) for family, keys in paired_keys.items()})
    if uploads.keys()-seen:
        raise ValueError("an upload does not descend from the current source-derived assignment")
    return dict(covered=counts,open_groups=open_count,terminal=terminal_count)


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--indices",required=True,type=Path)
    parser.add_argument("--artifact-metadata",required=True,type=Path)
    parser.add_argument("--retries",required=True,type=Path)
    parser.add_argument("--affine-coverage",type=Path)
    parser.add_argument("--muscl-coverage", type=Path)
    parser.add_argument("--base",required=True)
    parser.add_argument("--head",required=True)
    parser.add_argument("--tree",required=True)
    args=parser.parse_args()
    args.retries.mkdir(parents=True)
    pages=json.loads(args.artifact_metadata.read_bytes())
    artifacts=artifacts_by_id(pages)
    identity = (args.base,args.head,args.tree)
    affine = {} if args.affine_coverage is not None else None
    muscl = {} if args.muscl_coverage is not None else None
    result=reconcile(Path(__file__).resolve().parents[2],identity,
                     records(args.indices,artifacts),args.retries,affine,muscl)
    for path, groups in ((args.affine_coverage, affine), (args.muscl_coverage, muscl)):
        if path is not None:
            path.write_bytes(canonical({"schema_version": 1, "candidate": identity, "groups": groups}) + b"\n")
    print(canonical(result).decode())
    sys.exit(int(any(result["open_groups"].values())))
