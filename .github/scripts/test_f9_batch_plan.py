"""Check the frozen installed assignment and retry accounting."""

import unittest
from pathlib import Path

from f9_batch_indices import verified
from f9_batch_plan import initial, retry


class BatchPlan(unittest.TestCase):
    def test_native_nominal_partition(self):
        root=Path(__file__).resolve().parents[2]
        shard=[initial(root,"b"*40,"a"*40,"c"*40,"nominal","",i) for i in range(32)]
        groups=[group for manifest in shard for group in manifest["groups"]]
        self.assertEqual(len(groups),54000)
        self.assertEqual(len({group["id"] for group in groups}),54000)
        selectors=[key for group in groups for key in group["selectors"]]
        self.assertEqual(len(selectors),78048)
        self.assertEqual(len(set(selectors)),78048)

    def test_checkpoint_does_not_credit_an_unexecuted_selector(self):
        manifest={"groups":[{"id":"a","selectors":["dispatch.a"]},{"id":"b","selectors":["dispatch.b"]}]}
        partial={0:{"committed":{"a":["dispatch.a"]},"terminal":[]}}
        self.assertEqual(verified(manifest,partial),({"a"},set()))
        changed={0:{"committed":{"a":["dispatch.b"]},"terminal":[]}}
        with self.assertRaises(ValueError):
            verified(manifest,changed)
        omitted={0:{"committed":{"b":["dispatch.b"]},"terminal":[]}}
        with self.assertRaises(ValueError):
            verified(manifest,omitted)
        duplicate={0:{"committed":{"a":["dispatch.a"]},"terminal":["a"]}}
        with self.assertRaises(ValueError):
            verified(manifest,duplicate)

    def test_retry_reconstructs_only_pending_assignments(self):
        root=Path(__file__).resolve().parents[2]
        manifest=initial(root,"b"*40,"a"*40,"c"*40,"nominal","",0)
        groups=manifest["groups"]
        committed,terminal={groups[0]["id"]},{groups[-1]["id"]}
        children=retry(manifest,committed,terminal)
        self.assertEqual([group for child in children for group in child["groups"]],groups[1:-1])
        self.assertEqual({child["parent"] for child in children},{manifest["sha256"]})
        singleton,=retry(manifest,{group["id"] for group in groups[:-1]},set())
        self.assertEqual(singleton["groups"],groups[-1:])
        self.assertEqual(retry(singleton,set(),set()),[])
        with self.assertRaises(ValueError):
            retry(manifest,committed,committed)
        with self.assertRaises(ValueError):
            retry(manifest,{"unassigned"},terminal)
