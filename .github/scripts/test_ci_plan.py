import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import ci_batch
import ci_plan as ci


class InstalledPlan(unittest.TestCase):
    def test_inventory_and_budget(self):
        plans = {k: ci.contract(k) for k in ci.CONTRACTS}
        for key, size in zip(ci.CONTRACTS, (59, 44, 54)):
            groups = plans[key][0]
            ids = [row for batches in groups.values() for batch in batches for row in batch]
            self.assertEqual(len(ids), size)
            self.assertEqual(len(set(ids)), size)
        summary = ci.budget("Candidate", plans, {"integration": 1, "documentation-ci": 1})
        self.assertEqual(summary["batches"], 33)
        self.assertEqual(summary["installed"], {"simulations": 163, "replays": 98, "controls": 44})
        with self.assertRaisesRegex(ValueError, "budget exceeded"):
            ci.budget("Component", plans, {"extra": 80})
        with patch("ci_plan.subprocess.check_output", return_value=b'["missing"]'):
            with self.assertRaisesRegex(ValueError, "inventory mismatch"):
                ci.contract("f7")
        with self.assertRaises(ValueError):
            ci.pack([{"id": "test", "wall_seconds_cap": 5401}])

    def test_dependencies(self):
        self.assertEqual(ci.selected(["specifications/fixtures/f07/input.json"]), {"f7"})
        self.assertEqual(ci.selected([ci.RUNNERS["f7"]]), {"f7", "f8"})
        for path in ["FVMain.lean", "lean-toolchain", ".github/workflows/installed.yml", "unknown"]:
            self.assertEqual(ci.selected([path]), set(ci.CONTRACTS))
        for name in ("f7_matrix", "f6_qualified_capture", "euler_qualified_matrix"):
            paths = [f"benchmarks/ReviewCases/{name}.py"]
            self.assertIn("qualified-release", ci.other_jobs("Candidate", paths))
            self.assertNotIn("f6", ci.selected(paths))
        self.assertIn("release", ci.other_jobs("Release", ["*"]))
        self.assertEqual(set(ci.other_jobs("Push", ["*"])), {"develop-cache", "documentation-ci"})

    def test_failure_missing_and_interruption(self):
        def simulate(key, row, archive, receipts):
            if row == "cancel":
                raise KeyboardInterrupt
            if row == "pass":
                (receipts / row).mkdir()
                (receipts / row / "receipt.json").write_text("{}")
            return int(row == "fail")

        with tempfile.TemporaryDirectory() as tmp, patch("ci_batch.run_case", simulate):
            root = Path(tmp)
            rows = ["fail", "missing", "pass"]
            self.assertEqual(ci_batch.execute("f7", rows, None, root / "one"), 1)
            self.assertEqual(json.loads((root / "one/outcomes.json").read_text()),
                             {"fail": "failure", "missing": "failure", "pass": "success"})
            with self.assertRaises(KeyboardInterrupt):
                ci_batch.execute("f7", ["cancel", "pass"], None, root / "two")
            self.assertEqual(json.loads((root / "two/outcomes.json").read_text()),
                             {"cancel": "incomplete", "pass": "incomplete"})

    def test_stale_install(self):
        with tempfile.TemporaryDirectory() as tmp, patch.dict("os.environ", GITHUB_SHA="current"):
            root = Path(tmp)
            (root / "product").mkdir()
            (root / "product/revision.txt").write_text("stale")
            ci.subprocess.run(["tar", "-cf", "product.tar", "product"], cwd=root, check=True)
            with self.assertRaisesRegex(ValueError, "stale"):
                ci_batch.run_case("f7", "case", root / "product.tar", root)
