import json
import unittest
from pathlib import Path

from f9_baseline_inventory import (
    classified, coverage_gaps, derive, periodic_line_provider_gaps, periodic_line_provider_keys,
    proposed_keys, unaccounted, validate_catalog,
)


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
            "euler.indexed-sheared.sheared-quad.subsonic-outflow.rusanov.muscl."
            "vanleer.blend.greedy.ssprk2.cfl-adaptive-final.f9-stage-v1"
        )
        self.assertIn(omitted, expected)
        retained = expected - {omitted}
        self.assertEqual(unaccounted(expected, retained, retained), {
            "coverage": [omitted],
            "checks": [omitted],
        })

    def test_all_joint_keys_have_bound_checks_and_results(self):
        root = Path(__file__).resolve().parents[2]
        prefix = root / "specifications/CONTRACTS-FV-EULER-HO"
        matrix = json.loads(prefix.with_name(prefix.name + "-matrix.json").read_text())
        results = json.loads(prefix.with_name(prefix.name + "-results.json").read_text())
        ids = {row["id"] for row in results["results"]}
        rows = list(classified(root, matrix))
        self.assertEqual(len(rows), len({row["id"] for row in rows}))
        from collections import Counter

        self.assertEqual(Counter(row["disposition"] for row in rows), {
            "adapter-missing": 78048, "available": 56, "premise-violated": 48, "prerequisite": 51840,
        })
        declared = {row["id"] for row in rows}
        refusals = {row["id"] for row in rows if row["disposition"] == "premise-violated"}
        positive = declared - refusals
        for row in rows:
            self.assertTrue(row["claims"])
            self.assertLessEqual(set(row["claims"]), ids)
        self.assertLessEqual(set(matrix["refusals"]), ids)
        pressure_cases = [row for row in rows if ".subsonic-outflow." in row["id"] and "boundary" in row]
        self.assertTrue(pressure_cases)
        self.assertTrue(all(row["boundary"] == "direct-open-momentum-pressure" for row in pressure_cases))
        self.assertTrue(all(row.get("prerequisite") == "F12"
                            for row in rows if ".triangle." in row["id"] and ".weno-js5." in row["id"]))
        self.assertEqual(coverage_gaps(root, positive, refusals, declared), {"refusal_checks": []})
        polygons = {row["id"] for row in rows if row["disposition"] == "adapter-missing" and
                    row["id"].split(".")[2] in {"triangle", "mixed-polygon", "nonaffine-polygon"}}
        self.assertEqual(len(polygons), 1296)
        omitted_polygon = next(key for key in sorted(polygons) if ".subsonic-outflow." in key)
        self.assertEqual(coverage_gaps(root, positive - {omitted_polygon}, refusals,
                                       declared - {omitted_polygon}), {
            "coverage": [omitted_polygon], "checks": [omitted_polygon], "refusal_checks": [],
        })
        omitted = "f9-stage-v1.weno-with-muscl-limiter.vanleer"
        self.assertEqual(coverage_gaps(root, positive, refusals - {omitted}, declared - {omitted}), {
            "coverage": [omitted], "checks": [omitted], "refusal_checks": [omitted],
        })

    def test_deleting_a_catalog_control_or_rule_is_detected(self):
        matrix = Path(__file__).resolve().parents[2] / "specifications/CONTRACTS-FV-EULER-HO-matrix.json"
        original = matrix.read_text()
        for change in (
            lambda m: m["refusals"]["F9-STENCIL"].remove("periodic-wrap-at-patch"),
            lambda m: m["required"]["correction:blend"]["controls"].remove("simultaneous-cell-budget"),
            lambda m: m["required"].pop("correction:check"),
            lambda m: m["required"]["always"]["claims"].remove("F9-FACE"),
            lambda m: m["boundary_contracts"].update({"slip-wall-pressure": "oriented-interior-pair"}),
        ):
            edited = json.loads(original)
            change(edited)
            with self.assertRaisesRegex(ValueError, "independent obligations"):
                validate_catalog(Path(__file__).resolve().parents[2], edited)

    def test_omitted_grading_provider_in_a_retained_group(self):
        root = Path(__file__).resolve().parents[2]
        matrix = json.loads((root / "specifications/CONTRACTS-FV-EULER-HO-matrix.json").read_text())
        expected = periodic_line_provider_keys(root)
        self.assertEqual(len(expected), 42)
        self.assertIn("periodic-line-graded.map.muscl.f9-stage-v1", expected)
        omitted = "periodic-line-graded.map.muscl.f9-stage-compact-v1"
        self.assertIn(omitted, expected)
        self.assertEqual(periodic_line_provider_gaps(root, expected, expected), {})
        retained = expected - {omitted}
        self.assertEqual(periodic_line_provider_gaps(root, retained, retained),
                         {"coverage": [omitted], "checks": [omitted]})
        matrix["periodic_line_provider_groups"]["periodic-line-graded"].remove("map")
        with self.assertRaisesRegex(ValueError, "independent obligations"):
            validate_catalog(root, matrix)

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
