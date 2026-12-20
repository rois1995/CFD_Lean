import unittest
from pathlib import Path

from f9_baseline_inventory import derive, proposed_keys, unaccounted


class PhysicalSelectorInventory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = derive(Path(__file__).resolve().parents[2])["f8_selector_cases"]

    def test_historical_routes_and_branches(self):
        rows = self.rows
        self.assertEqual(len({row["id"] for row in rows}), len(rows))
        self.assertEqual({row["geometry"] for row in rows}, {"bounded-1d", "indexed-2d"})
        self.assertEqual({row["integrator"] for row in rows}, {"fe", "ssprk3"})
        self.assertEqual({row["reconstruction"] for row in rows}, {"first-order"})
        self.assertEqual({row["flux"] for row in rows}, {"rusanov"})
        self.assertEqual({row["branch"] for row in rows}, {
            "slip-wall-pressure", "slip-wall-reflected", "symmetry", "far-field",
            "subsonic-inflow", "supersonic-inflow", "subsonic-outflow", "supersonic-outflow",
        })


    def test_joint_proposal_inventory_detects_double_omission(self):
        expected = proposed_keys(Path(__file__).resolve().parents[2])
        omitted = (
            "euler.indexed-sheared.subsonic-outflow.rusanov.muscl."
            "vanleer.blend.greedy.ssprk2.cfl-adaptive-final"
        )
        self.assertIn(omitted, expected)
        retained = expected - {omitted}
        self.assertEqual(unaccounted(expected, retained, retained), {
            "coverage": [omitted],
            "checks": [omitted],
        })

    def test_removal_from_both_lists_is_detected(self):
        expected = {row["id"] for row in self.rows}
        omitted = "bounded-1d.first-order.rusanov.ssprk3.subsonic-outflow"
        self.assertIn(omitted, expected)
        self.assertEqual(unaccounted(expected, expected, expected), {})
        truncated = expected - {omitted}
        self.assertEqual(unaccounted(expected, truncated, truncated), {
            "coverage": [omitted],
            "checks": [omitted],
        })


if __name__ == "__main__":
    unittest.main()
