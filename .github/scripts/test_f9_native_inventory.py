from contextlib import redirect_stdout
from io import StringIO
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from f9_baseline_inventory import proposed_keys
import f9_native_inventory as inventory
from f9_test_support import add_f9_script_path

add_f9_script_path()

from f9_native_inventory import check_active_options, missing_controls, native_coverage, native_keys
from f9_native_inventory import periodic_reconstruction_gaps, refusal_dimensions, report, supported_first_order_gaps


class NativeInventory(unittest.TestCase):
    def test_reconstruction_pilot_records_a_deviation_and_runs_each_remaining_capture_once(self):
        import check_f9_reconstruction_refusal as pilot

        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            cases = root / "install/share/cfdlean/f9"
            cases.mkdir(parents=True)
            binary = root / "install/bin/fv1d"
            binary.parent.mkdir()
            binary.write_bytes(b"synthetic executable identity")
            pins = {}
            for name in ("deviation", "following"):
                fixture = cases / f"{name}.json"
                fixture.write_text("{}")
                pins[name] = (pilot.digest_path(fixture), {})

            def invoke(binary, target, args, expected_exit, name):
                if target.name == "deviation" and name == "flag-off":
                    raise ValueError("synthetic unexpected exit")
                if name == "replay":
                    return b'{"status":"verified"}'
                output = args[3]
                output.mkdir()
                (output / "f9-trace.json").write_text("{}")
                return b""

            evidence = root / "evidence"
            with patch.object(pilot, "reconstruction_budget_cases", return_value=pins), \
                    patch.object(pilot, "native_command", side_effect=invoke) as native:
                with self.assertRaisesRegex(ValueError, "A19 checks remain open"):
                    pilot.check_install(root / "install", evidence)
            self.assertEqual([(call.args[1].name, call.args[-1]) for call in native.call_args_list], [
                (fixture, role) for fixture in pins for role in ("flag-off", "flag-on", "replay")
            ])
            deviations = json.loads((evidence / "deviation/discrepancies.json").read_text())
            self.assertEqual(set(deviations), {"flag-off", "trace-parity"})
            self.assertFalse((evidence / "following/discrepancies.json").exists())

    def test_ssprk3_jobs_partition_the_same_full_groups(self):
        from check_f9_periodic_reconstruction import GROUPS, SSPRK3_SHARDS, group_selection, name_for

        groups = ("periodic-cartesian-ssprk3", "periodic-sheared-ssprk3")
        expected_aliases = {
            f"{group}-{parity}": (group, parity) for group in groups for parity in range(2)
        }
        self.assertEqual(SSPRK3_SHARDS, expected_aliases)
        self.assertTrue(set(GROUPS).isdisjoint(SSPRK3_SHARDS))

        root = Path(__file__).resolve().parents[2]
        workflow = (root / ".github/workflows/f9-samples.yml").read_text()
        geometry_job = workflow.split("\n  geometry:\n", 1)[1].split("\n  affine:\n", 1)[0].splitlines()
        for group in groups:
            with self.subTest(group=group):
                self.assertNotIn(f"          - {group}", geometry_job)
                geometry, rows = group_selection(group)
                whole = [name_for(*row) for row in rows]
                self.assertEqual(len(set(whole)), 640)
                shards = []
                for parity in range(2):
                    alias = f"{group}-{parity}"
                    self.assertEqual(geometry_job.count(f"          - {alias}"), 1)
                    shard_geometry, selected = group_selection(alias)
                    self.assertEqual(shard_geometry, geometry)
                    names = [name_for(*row) for row in selected]
                    self.assertEqual(len(names), 320)
                    self.assertEqual(names, whole[parity::2])
                    shards.append(set(names))
                self.assertTrue(shards[0].isdisjoint(shards[1]))
                self.assertEqual(shards[0] | shards[1], set(whole))

    def test_legacy_epo_scale_projection_preserves_the_stage_and_rejects_other_metadata(self):
        from f9_temporal_contact import legacy_epo_scale_stage

        bounds = {"lower": "-2", "upper": "-1"}
        metadata = {"precision_bits": 160, "witness": "outward-interval", "identity_id": None}
        budget = bounds | metadata
        row = {"budget_residual": budget, "precision_bits": 160, "density": "1"}
        stage = {"input_words": ["1"], "epo_stage_checks": {"cells": [row], "factor": "1"}}
        projected = legacy_epo_scale_stage(stage)
        expected = stage | {"epo_stage_checks": stage["epo_stage_checks"] | {
            "cells": [row | {"budget_residual": bounds}]
        }}
        self.assertEqual(projected, expected)
        self.assertEqual(stage["epo_stage_checks"]["cells"][0]["budget_residual"], bounds | metadata)
        malformed = (
            budget | {"extra": "unexpected"},
            budget | {"witness": "exact-identity"},
            budget | {"identity_id": "same-entropy-record"},
            budget | {"precision_bits": 320},
            budget | {"precision_bits": 160.0},
            {key: value for key, value in budget.items() if key != "identity_id"},
        )
        for bad in malformed:
            with self.subTest(budget=bad), self.assertRaises(AssertionError):
                altered = stage | {"epo_stage_checks": {"cells": [row | {"budget_residual": bad}]}}
                legacy_epo_scale_stage(altered)

    def test_coverage_rejects_a_refusal_sidecar_as_a_trajectory(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            case = root/"install/share/cfdlean/f9/refused.json"
            case.parent.mkdir(parents=True)
            case.write_text('{"schema_version":2}')
            receipt = root/"receipts/refused/receipt.json"
            trace = receipt.parent/"run/f9-trace.json"
            trace.parent.mkdir(parents=True)
            from check_f9_installed import REFUSAL_KINDS, inspect
            from check_f9_reconstruction_blend import check_trace
            from check_f9_spatial import require_trajectory as require_spatial_trajectory

            for kind in sorted(REFUSAL_KINDS):
                report = {"kind": kind, "guarantee": False}
                trace.write_text(json.dumps(report))
                with self.subTest(kind=kind):
                    with self.assertRaisesRegex(ValueError, "refusal evidence cannot supply selector credit"):
                        inventory.check_trace(receipt, {"case": "refused"}, root/"install", {})
                    with self.assertRaisesRegex(ValueError, "refusal evidence cannot supply selector credit"):
                        inspect(report, {}, case, root/"install/bin/fv2d")
                    with self.assertRaisesRegex(ValueError, "refusal evidence cannot supply selector credit"):
                        check_trace({}, report)
                    with self.assertRaisesRegex(ValueError, "refusal evidence cannot supply selector credit"):
                        require_spatial_trajectory(report)

    def test_ordered_quadrilateral_geometry_without_tensor_extension(self):
        from fractions import Fraction
        from check_f8_installed import indexed_mesh, word
        from check_f9_installed import decoded
        from f9_affine_geometry import validate_geometry

        mesh = indexed_mesh((2, 2), (("0", "1"), ("0", "1")), shear="1/4")
        case = {"mesh": mesh, "boundary_condition": {"kind": "euler-physical-v2"}}

        def words(values):
            return [word(float(Fraction(value))) for value in values]

        report = {"vertices": [[words(vertex) for vertex in cell["vertices"]] for cell in mesh["cells"]],
                  "volumes": [words([cell["volume"]])[0] for cell in mesh["cells"]],
                  "inside": [{"owner": face["owner"], "neighbour": face["neighbour"],
                              "area_words": words(face["area"])} for face in mesh["faces"]],
                  "outside": [{"owner": face["owner"], "patch": face["name"],
                               "area_words": words(face["area"]), "sample_words": words(face["center"])}
                              for face in mesh["boundaries"]]}
        trace = {"run": {"mesh": report, "steps": []}}
        self.assertEqual(validate_geometry(case, trace, decoded)["chart_shear"], Fraction(1, 4))
        face = report["outside"][0]
        area = face["area_words"]
        face["area_words"] = words((9, 0))
        with self.assertRaises(AssertionError):
            validate_geometry(case, trace, decoded)
        face["area_words"] = area
        corners = mesh["cells"][0]["vertices"]
        mesh["cells"][0]["vertices"] = corners[1:] + corners[:1]
        corners = report["vertices"][0]
        report["vertices"][0] = corners[1:] + corners[:1]
        with self.assertRaisesRegex(ValueError, "requires a native tensor witness"):
            validate_geometry(case, trace, decoded)

    def test_refusal_scope_follows_the_underlying_feature(self):
        self.assertEqual(refusal_dimensions("f9-stage-v1.historical-window-on-f9-path.na"), {1})
        self.assertEqual(refusal_dimensions("f9-stage-v1.invalid-affine-chart.na"), {2})
        self.assertEqual(refusal_dimensions("f9-stage-v1.insufficient-stencil.na"), {1, 2})

    def test_supported_first_order_rejects_missing_case_or_control(self):
        used = "euler.periodic-line.segment.periodic.rusanov.first-order.na.legacy.greedy.fe.fixed-dt.f9-stage-v1"
        graded = used.replace("periodic-line", "periodic-line-graded")
        controls = {"stage-clock", "changed-trace-word"}
        expected = {used: controls, graded: controls}
        self.assertEqual(supported_first_order_gaps(expected, {used: {"stage-clock"}}), [graded, used])
        self.assertEqual(supported_first_order_gaps(expected, {used: controls, graded: controls}), [])
        indexed = "euler.indexed-copy-owner-sheared.sheared-quad.copy-owner.rusanov.first-order.na.legacy.greedy.fe.fixed-dt.f9-stage-v1"
        self.assertEqual(supported_first_order_gaps({indexed: controls}, {}), [indexed])
        physical = indexed.replace("indexed-copy-owner-sheared", "indexed-sheared").replace(
            ".copy-owner.", ".subsonic-outflow.")
        self.assertEqual(supported_first_order_gaps({physical: controls}, {}), [physical])
        self.assertEqual(supported_first_order_gaps({physical: controls}, {physical: controls}), [])

    def test_new_compiled_correction_cannot_disappear_from_both_lists(self):
        root = Path(__file__).resolve().parents[2]
        source = (root / "CFDLean/Exec/FV/Contracts/EulerHO/Options.lean").read_text()
        expected = proposed_keys(root)
        check_active_options(source, expected)
        changed = source.replace('"blend-reconstruction"]', '"blend-reconstruction", "new-rule"]', 1)
        self.assertNotEqual(changed, source)
        with self.assertRaisesRegex(ValueError, "correction.*new-rule"):
            check_active_options(changed, expected)

    def test_joint_amendment_census_and_double_omission(self):
        from collections import Counter
        from f9_amendment_inventory import derive
        from f9_baseline_inventory import unaccounted

        root = Path(__file__).resolve().parents[2]
        affine, blend = derive(root)
        def counts(keys):
            return dict(Counter(key.rsplit(".", 1)[1] for key in keys))
        self.assertEqual(counts(affine), {
            "f9-stage-v1": 345600, "f9-stage-compact-v1": 345600, "f9-spatial-v1": 26240,
        })
        self.assertEqual(counts(blend), {
            "f9-stage-v1": 14976, "f9-stage-compact-v1": 14976, "f9-spatial-v1": 512,
        })
        omitted = (
            "rectangular.uniform.oblique.ordered|euler.indexed-rectangular.rectangle."
            "subsonic-inflow.rusanov.muscl.vanleer.check.endpoints.fe.fixed-dt.f9-stage-compact-v1"
        )
        self.assertIn(omitted, affine)
        retained = affine - {omitted}
        self.assertEqual(unaccounted(affine, retained, retained),
                         {"coverage": [omitted], "checks": [omitted]})
        nominal = (
            "euler.periodic-sheared.sheared-quad.periodic.rusanov.weno-js5.na."
            "blend-reconstruction.greedy.ssprk3.cfl-fixed-final.f9-stage-compact-v1"
        )
        self.assertIn(nominal, blend)
        retained = blend - {nominal}
        self.assertEqual(unaccounted(blend, retained, retained),
                         {"coverage": [nominal], "checks": [nominal]})

    def test_periodic_mesh_requires_independently_derived_reconstructed_cases(self):
        root = Path(__file__).resolve().parents[2]
        expected = proposed_keys(root)
        controls = {"realized-transfer", "stage-clock", "changed-trace-word", "mean-and-face-polynomial"}
        observed = {key: controls for key in expected}
        missing_case = "euler.periodic-line-graded.segment.periodic.rusanov.muscl.barth-jespersen.blend.greedy.ssprk3.cfl-fixed-final.f9-stage-v1"
        missing_mutation = "euler.periodic-sheared.sheared-quad.periodic.rusanov.weno-js5.na.epo.wave-bound.ssprk2.cfl-fixed-steps.f9-stage-v1"
        observed.pop(missing_case)
        observed[missing_mutation] = controls - {"changed-trace-word"}
        self.assertEqual(periodic_reconstruction_gaps(expected, observed), [missing_case, missing_mutation])
        observed[missing_case] = observed[missing_mutation] = controls
        self.assertEqual(periodic_reconstruction_gaps(expected, observed), [])

    def test_complete_fallback_cannot_close_a_reconstructed_selector(self):
        scripts = Path(__file__).resolve().parents[2] / "scripts"
        with patch.object(sys, "path", [str(scripts), *sys.path]):
            from check_f9_reconstruction_blend import has_high_transfer

        face = {"factor":"1/2", "high":{"status":"available"}, "applied_transfer_words":["7"],
                "low":{"transfer_words":["3"]}}
        proof = {"selection_reason":"all-zero-certified","interior":[face],"boundary":[]}
        trace = {"run":{"steps":[{"stages":[{"kind":"forward","reconstruction_blend":proof}]}]}}
        self.assertFalse(has_high_transfer(trace))
        proof["selection_reason"] = "high-unavailable"
        self.assertFalse(has_high_transfer(trace))
        proof["selection_reason"] = "face-limited"
        self.assertTrue(has_high_transfer(trace))
        face["applied_transfer_words"] = ["3"]
        self.assertFalse(has_high_transfer(trace))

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
            controls = native_coverage(root)
            self.assertEqual(missing_controls({executed: {"stage-clock"}}, controls), {executed:["stage-clock"]})
            (row / "receipt.json").write_text(json.dumps(receipt | {"checked_controls":["stage-clock"]}))
            self.assertEqual(missing_controls({executed: {"stage-clock"}}, native_coverage(root)), {})
            (row / "receipt.json").unlink()
            with self.assertRaisesRegex(ValueError, "missing installed selection receipt"):
                native_keys(root)


    def test_complete_cli_requires_the_compact_batch_receipt(self):
        root = Path(__file__).resolve().parents[2]
        identity = ("a"*40,"b"*40,"c"*40)
        keys = ["pressure.f9-stage-compact-v1","symmetry.f9-stage-compact-v1"]
        manifest = {"sha256":"root", "groups":[{"id":"visit","selectors":keys}]}
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            (folder/"selector-refusals").mkdir()
            (folder/"selector-refusals/receipt.json").write_text('{"refused_selectors": {}}')
            (folder/"revision.txt").write_text("merge\ntree\n"+"\n".join(identity[1:])+"\n")
            receipt = folder/"affine-batch.json"
            args = [str(root), str(folder), "--install", str(folder), "--require-complete",
                    "--batch-affine-coverage", str(receipt), "--candidate-base", identity[0]]
            for status, expected_exit in [
                    (None,1), ({"checked":[],"open":[],"terminal":["visit"]},1),
                    ({"checked":["visit"],"open":[],"terminal":[]},0)]:
                if status is not None:
                    receipt.write_text(json.dumps({"schema_version":1,"candidate":identity,"groups":{"root":status}}))
                stdout = StringIO()
                with patch.multiple(inventory, classified=lambda *_: [], check_active_options=lambda *_: None,
                                    native_coverage=lambda *_: {}, compact_coverage=lambda *_: [],
                                    check_polygon_receipts=lambda *_: None,
                                    line_provider_coverage=lambda *_: [], refusal_keys=lambda *_: [],
                                    observed_affine_open=lambda *_: (set(),set()),
                                    check_reconstruction_special_receipts=lambda *_: set()), \
                        patch("f9_amendment_inventory.derive", return_value=(set(keys),set())), \
                        patch("f9_amendment_inventory.members", return_value=[]), \
                        patch("f9_amendment_inventory.check_affine_compact_partition"), \
                        patch("f9_amendment_inventory.variant_classes", return_value=[("rectangle","variant")]), \
                        patch("f9_batch_plan.initial", return_value=manifest), \
                        patch.dict("f9_batch_plan.SHARDS", {"affine":1}), \
                        redirect_stdout(stdout), self.assertRaises(SystemExit) as result:
                    inventory.main(args)
                self.assertEqual(result.exception.code,expected_exit)
                report = json.loads(stdout.getvalue())["amendments"]["affine"]
                self.assertEqual(report["coverage"]["sample"], keys if expected_exit else [])
                self.assertEqual(report["checks"]["sample"], keys if expected_exit else [])
