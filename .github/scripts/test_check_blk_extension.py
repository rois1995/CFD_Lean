import unittest
from unittest.mock import patch

from check_blk_extension import EXTENSION, UMBRELLA, VERIFIER, check


CORE = "CFDLean/Exec/FV/Contracts/Blocks/FirstOrder.lean"
HLL = EXTENSION + "HLL.lean"
CORE_IMPORT = b"import CFDLean.Exec.FV.Contracts.Blocks.FirstOrder\n"
HLL_IMPORT = b"import CFDLean.Exec.FV.Contracts.Blocks.Extension.HLL\n"


def verifier_bytes(pin):
    return b'RAW_TYPES_SHA256 = "' + pin * 64 + b'"\n'


class BlkExtensionTests(unittest.TestCase):
    def test_non_extension_change(self):
        with patch("check_blk_extension.git", return_value=(CORE + "\0").encode()):
            self.assertEqual(check("base", "head"), [])

    def test_extension_allows_new_import_and_evidence_pin(self):
        diff = ("\0".join((HLL, UMBRELLA, VERIFIER)) + "\0").encode()
        contents = [diff, CORE_IMPORT, CORE_IMPORT + HLL_IMPORT, verifier_bytes(b"a"), verifier_bytes(b"b")]
        with patch("check_blk_extension.git", side_effect=contents):
            self.assertEqual(check("base", "head"), [])

    def test_extension_rejects_core_workflow_and_unrelated_umbrella_or_verifier_edits(self):
        workflow = ".github/workflows/lean-verification.yml"
        diff = ("\0".join((CORE, HLL, UMBRELLA, VERIFIER, workflow)) + "\0").encode()
        contents = [diff, CORE_IMPORT, HLL_IMPORT, verifier_bytes(b"a"), verifier_bytes(b"b") + b"changed()\n"]
        with patch("check_blk_extension.git", side_effect=contents):
            errors = check("base", "head")
        self.assertIn(CORE, errors)
        self.assertIn(workflow, errors)
        self.assertTrue(any(error.startswith(f"{UMBRELLA} ") for error in errors))
        self.assertTrue(any(error.startswith(f"{VERIFIER} ") for error in errors))
