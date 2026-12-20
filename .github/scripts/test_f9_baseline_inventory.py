import unittest
from pathlib import Path

from f9_baseline_inventory import derive


class PhysicalSelectorInventory(unittest.TestCase):
    def test_historical_routes_and_branches(self):
        rows = derive(Path(__file__).resolve().parents[2])["f8_selector_cases"]
        self.assertEqual(len({row["id"] for row in rows}), len(rows))
        self.assertEqual({row["geometry"] for row in rows}, {"bounded-1d", "indexed-2d"})
        self.assertEqual({row["integrator"] for row in rows}, {"fe", "ssprk3"})
        self.assertEqual({row["reconstruction"] for row in rows}, {"first-order"})
        self.assertEqual({row["flux"] for row in rows}, {"rusanov"})
        self.assertEqual({row["branch"] for row in rows}, {
            "slip-wall-pressure", "slip-wall-reflected", "symmetry", "far-field",
            "subsonic-inflow", "supersonic-inflow", "subsonic-outflow", "supersonic-outflow",
        })


if __name__ == "__main__":
    unittest.main()
