"""Reconcile staged F9 batch evidence against the independent selector obligations."""

from argparse import ArgumentParser
import json
from pathlib import Path
import sys

from f9_batch_evidence import reconcile
from f9_batch_plan import SHARDS, initial
from f9_amendment_inventory import variant_classes


def reconcile_family(root, install, archive, revision, family):
    variants = [variant for _,variant in variant_classes()] if family.startswith("affine") else [""]
    attempted, covered, open_groups = set(),set(),[]
    for variant in sorted(variants):
        for slot in range(SHARDS[family]):
            manifest = initial(root,*revision,family,variant,slot)
            verified,pending,ancestry = reconcile(install,manifest,archive)
            assert not attempted & ancestry
            attempted.update(ancestry)
            for keys in verified.values():
                assert not covered.intersection(keys)
                covered.update(keys)
            open_groups.extend(pending)
    return covered,open_groups,attempted


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--install",required=True,type=Path)
    parser.add_argument("--artifacts",required=True,type=Path)
    parser.add_argument("--base",required=True)
    parser.add_argument("--head",required=True)
    parser.add_argument("--tree",required=True)
    parser.add_argument("--families",required=True,nargs="+",choices=("nominal","affine","producer","affine-first-order"))
    opts=parser.parse_args()
    root=Path(__file__).resolve().parents[2]
    attempts = set()
    reports = {}
    open_count = 0
    families = set(opts.families)
    for family in sorted(families):
        covered, missing, ancestry = reconcile_family(root,opts.install,opts.artifacts,
                                                       (opts.base,opts.head,opts.tree),family)
        assert not attempts & ancestry
        attempts.update(ancestry)
        reports[family] = dict(covered=len(covered),open_groups=len(missing),open_group_ids=missing)
        open_count += len(missing)
    unknown = {path.name for path in opts.artifacts.iterdir()}-attempts
    if unknown:
        raise ValueError(f"{len(unknown)} uploaded manifest identities are outside the verified ancestry")
    print(json.dumps(reports,sort_keys=True))
    return int(open_count!=0)


if __name__=="__main__":
    sys.exit(main())
