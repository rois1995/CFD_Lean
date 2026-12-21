import json
import tempfile
import unittest
from pathlib import Path

from f9_native_inventory import native_keys, report


class NativeInventory(unittest.TestCase):
    def test_partial_execution_does_not_cover_a_missing_selector(self):
        executed = "euler.indexed-sheared.sheared-quad.far-field.rusanov.muscl.vanleer.blend.greedy.fe.fixed-dt.f9-stage-v1"
        missing = executed.replace("far-field", "subsonic-outflow")
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            row = root / "f9-test"
            row.mkdir()
            receipt = {"case": row.name, "executed_selectors": [executed],
                       **{f"{name}_sha256": "a" * 64 for name in ("case", "executable", "trace")}}
            (row / "receipt.json").write_text(json.dumps(receipt))
            observed = native_keys(root)
            self.assertEqual(report({executed, missing}, observed),
                             {"required": 2, "observed": 1, "missing": [missing], "unexpected": []})
            (row / "receipt.json").unlink()
            with self.assertRaisesRegex(ValueError, "missing installed selection receipt"):
                native_keys(root)
