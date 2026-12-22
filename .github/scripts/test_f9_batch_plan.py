"""Check the frozen installed assignment and retry accounting."""

from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from f9_test_support import add_f9_script_path

add_f9_script_path()

from f9_amendment_inventory import check_affine_compact_partition
from f9_batch_indices import reconcile, records, verified
from f9_batch_metadata import artifacts_by_id, audit_scope, published_checkpoints, stable_pages
from f9_batch_plan import MUSCL_FAMILIES, REFUSAL_FAMILIES, canonical, initial, nominal_partition, nominal_refusal_partition, obligations, retry, signed, verified_pair_keys
from f9_native_inventory import affine_batch_keys, observed_affine_shards


class BatchPlan(unittest.TestCase):
    def test_native_nominal_partition(self):
        root=Path(__file__).resolve().parents[2]
        shard=[initial(root,"b"*40,"a"*40,"c"*40,"nominal","",i) for i in range(32)]
        groups=[group for manifest in shard for group in manifest["groups"]]
        self.assertEqual(len(groups), 53038)
        pairs = {family: [initial(root, "b"*40, "a"*40, "c"*40, family, "", i)
                          for i in range(32)] for family in MUSCL_FAMILIES}
        for family, manifests in pairs.items():
            tasks = [task for manifest in manifests for task in manifest["groups"]]
            self.assertEqual(len(tasks), 1920)
            self.assertEqual(len({task["id"] for task in tasks}), 1920)
            self.assertEqual(len(verified_pair_keys(tasks, {task["id"] for task in tasks})), 1536)
        compact = [task for manifest in pairs["nominal-muscl"] for task in manifest["groups"]
                   if task["role"] == "original"]
        refusal_pairs = {family: [task for i in range(32)
                                  for task in initial(root,"b"*40,"a"*40,"c"*40,family,"",i)["groups"]]
                         for family in REFUSAL_FAMILIES}
        self.assertEqual({family:len(tasks) for family,tasks in refusal_pairs.items()},
                         {"nominal-refusal-compact":4,"nominal-refusal-stage":126})
        stage = refusal_pairs["nominal-refusal-stage"]
        self.assertEqual(len(verified_pair_keys(stage, {task["id"] for task in stage},
                                                ("negative", "positive"), unique_selectors=True)), 107)
        ordered_stage = nominal_refusal_partition(root)[1]["nominal-refusal-stage"]
        prior_slots = [[position % 32, pair[0]["pair"]]
                       for position, pair in enumerate(ordered_stage[:60])]
        self.assertEqual(sha256(canonical(prior_slots) + b"\n").hexdigest(),
                         "881c8a19cea12f1a46eefdd71014e259792b6925ec9835d967114d6d01766f02")
        refusal_compact = [task for task in refusal_pairs["nominal-refusal-compact"] if task["role"]=="negative"]
        combined = groups + compact + refusal_compact
        self.assertEqual(len(combined), 54000)
        selectors = [key for group in combined for key in group["selectors"]]
        self.assertEqual(len(selectors), 78048)
        self.assertEqual(set(selectors), {key for _, keys in obligations(root, "nominal", "") for key in keys})

    def test_refusal_pair_requires_distinct_checked_roles(self):
        roles = ("negative", "positive")
        negative, positive = [{"id": role, "role": role, "pair": "identity", "selectors": ["wall"]}
                              for role in roles]
        tasks = [negative, positive]
        self.assertEqual(verified_pair_keys(tasks, {"negative"}, roles), set())
        self.assertEqual(verified_pair_keys(tasks, set(roles), roles), {"wall"})
        with self.assertRaises(ValueError):
            verified_pair_keys([negative, positive | {"id": "negative"}], {"negative"}, roles)
        duplicates = tasks + [task | {"pair": "foreign", "id": task["id"]+"-foreign"} for task in tasks]
        with self.assertRaises(ValueError):
            verified_pair_keys(duplicates, set(roles) | {"negative-foreign", "positive-foreign"}, roles, unique_selectors=True)

    def test_refusal_positive_controls_wait_for_the_matched_negative(self):
        from f9_native_inventory import refusal_batch_controls
        negative, positive = [{"id": role, "role": role, "pair": "matched", "selectors": ["wall"]}
                              for role in ("negative", "positive")]
        manifest = signed({"family": "nominal-refusal-stage", "groups": [negative, positive]})
        identity = ("b", "h", "t")
        with TemporaryDirectory() as work, patch("f9_batch_indices.roots", return_value=[manifest]):
            folder = Path(work)
            audit = {manifest["sha256"]: {0: {"committed": {
                "negative": {"selectors":["wall"],"controls":[]}}, "terminal":[]}}}
            roles = {}
            totals = reconcile(folder, identity, audit, folder, muscl_coverage=roles)
            self.assertEqual(totals["covered"], {"nominal-refusal-stage":0})
            self.assertEqual(refusal_batch_controls(
                {"schema_version":1,"candidate":identity,"groups":roles},identity,[manifest]), {})
            retry_manifest, = retry(manifest, {"negative"}, set())
            audit[retry_manifest["sha256"]] = {0: {"committed": {
                "positive":{"selectors":["wall"],"controls":["stage-clock"]}}, "terminal":[]}}
            totals = reconcile(folder, identity, audit, folder, muscl_coverage=roles)
            self.assertEqual(totals["covered"], {"nominal-refusal-stage":1})
            self.assertEqual(refusal_batch_controls(
                {"schema_version":1,"candidate":identity,"groups":roles},identity,[manifest]),
                {"wall":{"stage-clock"}})
            roles[manifest["sha256"]]["controls"].pop("positive")
            with self.assertRaises(ValueError):
                refusal_batch_controls({"schema_version":1,"candidate":identity,"groups":roles},identity,[manifest])

    def test_epo_mean_control_is_joined_only_from_the_checked_negative_role(self):
        from f9_native_inventory import refusal_batch_controls

        negative = {"id": "neg", "role": "negative", "pair": "matched", "selectors": ["wall"],
                    "mean_budget_diagnosis_sha256": "a"*64}
        positive = {"id": "pos", "role": "positive", "pair": "matched", "selectors": ["wall"]}
        manifest = signed({"family": "nominal-refusal-stage", "groups": [negative, positive]})
        identity = ("b", "h", "t")
        role_controls = {"neg": ["mean-over-budget"], "pos": ["active-radial-factor"]}

        def verify(controls, remaining=()):
            status = {"checked": sorted(controls), "open": list(remaining), "terminal": [], "controls": controls}
            evidence = {"schema_version": 1, "candidate": identity, "groups": {manifest["sha256"]: status}}
            return refusal_batch_controls(evidence, identity, [manifest])

        self.assertEqual(verify(role_controls), {"wall": {"active-radial-factor", "mean-over-budget"}})
        self.assertEqual(verify({"neg": role_controls["neg"]}, ("pos",)), {})
        self.assertEqual(verify({"pos": role_controls["pos"]}, ("neg",)), {})
        with self.assertRaisesRegex(ValueError, "independently verified negative role"):
            verify({"neg": [], "pos": ["active-radial-factor", "mean-over-budget"]})
        with self.assertRaisesRegex(ValueError, "omitted the active radial factor"):
            verify({"neg": ["mean-over-budget"], "pos": ["stage-clock"]})

    def test_paired_reconciliation_credits_only_a_checked_pair(self):
        def task(role):
            return {"id": role, "role": role, "pair": "matched", "selectors": ["wall"]}

        original, companion = map(task, ("original", "companion"))
        manifest = signed({"family": "nominal-muscl", "groups": [original, companion]})
        first = {0: {"committed": {"original": ["wall"]}, "terminal": []}}
        resumed, = retry(manifest, verified(manifest, first)[0], set())
        assert resumed["groups"] == [companion]
        with TemporaryDirectory() as work, patch("f9_batch_indices.roots", return_value=[manifest]):
            folder = Path(work)
            audit = {manifest["sha256"]: first}
            self.assertEqual(reconcile(folder, (), audit, folder)["covered"], {"nominal-muscl": 0})
            audit[resumed["sha256"]] = {0: {"committed": {"companion": ["wall"]}, "terminal": []}}
            self.assertEqual(reconcile(folder, (), audit, folder)["covered"], {"nominal-muscl": 1})
        for altered in ([original, original], [original], [original, companion | {"pair": "foreign"}]):
            with self.assertRaises(ValueError):
                verified_pair_keys(altered, {"original", "companion"})

    def test_paired_archive_refuses_swapped_role_case_digest_and_profile(self):
        from f9_batch_cases import resolve_case
        from f9_batch_evidence import observed
        from hashlib import sha256
        from f9_batch_plan import canonical
        import tarfile

        root = Path(__file__).resolve().parents[2]
        with TemporaryDirectory() as work:
            scratch = Path(work)
            (scratch/"bin").mkdir()
            binary = scratch/"bin/fv1d"
            binary.write_bytes(b"fixture executable")
            for family, suffix in MUSCL_FAMILIES.items():
                with self.subTest(family=family):
                    manifest = initial(root, "b"*40, "a"*40, "c"*40, family, "", 0)
                    task = manifest["groups"][0]
                    case, *_ = resolve_case(scratch, family, task)
                    profile = suffix[1:]
                    wrong_profile = "f9-stage-v1" if profile == "f9-stage-compact-v1" else "f9-stage-compact-v1"
                    evidence = {"case_sha256": sha256(canonical(case)).hexdigest(),
                                "executable_sha256": sha256(binary.read_bytes()).hexdigest(),
                                "role": task["role"], "pair": task["pair"]}
                    (scratch/"case.json").write_bytes(canonical(case))
                    (scratch/"f9-trace.json").write_bytes(canonical({"kind": wrong_profile}))
                    archive_path = scratch/"archive.tar.gz"
                    with tarfile.open(archive_path, "w:gz") as archive:
                        archive.add(scratch/"case.json", arcname="case.json")
                        archive.add(scratch/"f9-trace.json", arcname="run/f9-trace.json")
                    for altered, reason in ((evidence | {"role": "companion"}, "paired witness role"),
                                            (evidence | {"case_sha256": "0"*64}, "case digest differs"),
                                            (evidence, "native report profile differs")):
                        with self.assertRaisesRegex(AssertionError, reason):
                            observed(scratch, manifest, task, {"evidence": altered}, archive_path)

    def test_paired_coverage_rejects_foreign_candidate_parent_and_omissions(self):
        from f9_native_inventory import muscl_batch_keys

        identity = ("b"*40, "a"*40, "c"*40)
        original = {"id": "original", "role": "original", "pair": "matched", "selectors": ["wall", "symmetry"]}
        companion = original | {"id": "companion", "role": "companion"}
        source = signed({"family": "nominal-muscl", "groups": [original, companion]})
        expected = {"schema_version": 1, "candidate": identity,
                    "groups": {source["sha256"]: {"checked": ["original", "companion"], "open": [], "terminal": []}}}
        self.assertEqual(muscl_batch_keys(expected, identity, [source]), {"wall", "symmetry"})
        for i in range(len(identity)):
            altered = identity[:i] + ("d"*40,) + identity[i+1:]
            with self.assertRaisesRegex(ValueError, "different candidate"):
                muscl_batch_keys(expected | {"candidate": altered}, identity, [source])
        first = {0: {"committed": {"original": original["selectors"]}, "terminal": []}}
        child, = retry(source, {"original"}, set())
        foreign = signed({key: value for key, value in child.items() if key != "sha256"} | {"parent": "f"*64})
        omitted = signed({"family": source["family"],
                          "groups": [item | {"selectors": ["wall"]} for item in source["groups"]]})
        evidence = {0: {"committed": {"original": ["wall"], "companion": ["wall"]}, "terminal": []}}
        with TemporaryDirectory() as work, patch("f9_batch_indices.roots", return_value=[source]):
            root = Path(work)
            with self.assertRaisesRegex(ValueError, "does not descend"):
                reconcile(root, identity, {source["sha256"]: first, foreign["sha256"]: {}}, root)
            with self.assertRaisesRegex(ValueError, "does not descend"):
                reconcile(root, identity, {omitted["sha256"]: evidence}, root)

    def test_paired_recipe_rejects_missing_compile_time_compact_symmetry(self):
        root = Path(__file__).resolve().parents[2]
        _, pairs = nominal_partition(root)
        row = next(pair[0] for pair in pairs
                   if any(".symmetry." in key and key.endswith(".f9-stage-compact-v1") for key in pair[0]["selectors"]))
        source = obligations(root, "nominal", "")
        altered = [(recipe, [key for key in keys if ".symmetry." not in key] if keys == row["selectors"] else keys)
                   for recipe, keys in source]
        with patch("f9_batch_plan.obligations", return_value=altered):
            with self.assertRaisesRegex(ValueError, "differ from the frozen assignment"):
                nominal_partition.__wrapped__(root)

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


class ArtifactMetadata(unittest.TestCase):
    def test_metadata_completeness_and_stabilization(self):
        def read(*items, total=None):
            return json.dumps([{"artifacts": list(items),
                                "total_count": len(items) if total is None else total}]).encode()

        item = {"id": 1, "name": "ordinary", "expired": False}
        first, stable = read(), read(item)
        trials = iter((first, read(item, total=2), stable, stable))
        self.assertEqual(stable_pages(lambda: next(trials), lambda: None)[0], stable)
        with self.assertRaises(ValueError):
            stable_pages(lambda: read(item, total=2), lambda: None)
        with self.assertRaises(ValueError):
            artifacts_by_id(json.loads(read(item, item)))
        with self.assertRaises(ValueError):
            artifacts_by_id([])
        with self.assertRaises(ValueError):
            artifacts_by_id([{"artifacts": [item], "total_count": 1},
                             {"artifacts": [], "total_count": 2}])

    def test_audit_scope_matches_javascript_and_retains_prior_attempts(self):
        path = Path(__file__).resolve().parents[1] / "actions/f9-batch-checkpoints/audit.mjs"
        sources = re.findall(r"/(\^f9-batch-[^/]+\$)/\.exec\(artifact\.name\)", path.read_text())
        self.assertEqual(len(sources), 2)
        identity = "a" * 64
        names = [f"f9-batch-plan-{identity}-a1", f"f9-batch-plan-{identity}-a2",
                 f"f9-batch-{identity}-0-a1", f"f9-batch-{identity}-0-a2",
                 f"f9-batch-{identity}-١-a1", f"f9-batch-plan-{identity}-a١",
                 f"f9-batch-audited-{identity}-0-a1"]
        records = {i: {"name": name, "expired": False} for i, name in enumerate(names, 1)}
        expected = {i for i, row in records.items()
                    if any(re.fullmatch(expr, row["name"], re.ASCII) for expr in sources)}
        self.assertEqual(set(audit_scope(records)), expected)
        self.assertEqual(expected, {1, 2, 3, 4})
        self.assertEqual(published_checkpoints(records), {3, 4})
        records[3]["expired"] = True
        self.assertEqual(published_checkpoints(records), {4})
        self.assertNotEqual(audit_scope({}), audit_scope({1: records[1]}))

    def test_empty_audit_keeps_retries_and_marker_only_singleton_stops(self):
        groups = [{"id": name, "selectors": [name]} for name in ("left", "right")]
        parent = signed({"family": "nominal", "groups": groups})
        first, second = retry(parent, set(), set())
        singleton, = retry(first, set(), set())
        with TemporaryDirectory() as work, patch("f9_batch_indices.roots", return_value=[parent]):
            root = Path(work)
            outputs = [root / name for name in ("empty", "roots-only", "attempted")]
            for folder in outputs:
                folder.mkdir()
            rows = records(root / "absent", {})
            (root / "index.json").write_text(json.dumps([{"manifest_sha256": parent["sha256"],
                                                          "uploads": []}]))
            initial = reconcile(root, (), rows, outputs[0])
            self.assertEqual(initial["open_groups"], {"nominal": 2})
            self.assertEqual(initial["covered"], {"nominal": 0})
            self.assertEqual(initial, reconcile(root, (), records(root, {}), outputs[1]))
            self.assertEqual({p.name: p.read_bytes() for p in outputs[0].iterdir()},
                             {p.name: p.read_bytes() for p in outputs[1].iterdir()})
            # These index entries are written by audit.mjs for attempted plan markers.
            attempted = {first["sha256"]: {}, singleton["sha256"]: {}}
            self.assertEqual(initial, reconcile(root, (), attempted, outputs[2]))
            self.assertEqual([p.stem for p in outputs[2].iterdir()], [second["sha256"]])
            with self.assertRaisesRegex(ValueError, "lack independent recheck"):
                records(root, {1: {"name": f"f9-batch-{'a' * 64}-0-a1", "expired": False}})
            with self.assertRaisesRegex(ValueError, "does not descend"):
                reconcile(root, (), {"a"*64: {}}, outputs[2])


class SharedAffineProducer(unittest.TestCase):
    def test_complete_source_partition(self):
        check_affine_compact_partition(Path(__file__).resolve().parents[2])

    def test_partition_rejects_omitted_duplicated_or_changed_recipe(self):
        variant = "rectangular.uniform.oblique.ordered"
        base = f"{variant}|euler.indexed-rectangular.rectangle"
        suffix = "rusanov.muscl.vanleer.check.endpoints.fe.fixed-dt.f9-stage-compact-v1"
        pressure, symmetry = (f"{base}.{branch}.{suffix}" for branch in ("slip-wall-pressure","symmetry"))
        recipe = ("affine.build", variant, "muscl", "vanleer", "check", "endpoints", "fe",
                  "fixed-dt", "f9-stage-compact-v1", "pressure")
        keys = [pressure, symmetry]
        with patch("f9_amendment_inventory.variant_classes", return_value=[("rectangular",variant)]), \
                patch("f9_amendment_inventory.campaign_keys", return_value=set(keys)), \
                patch("f9_batch_plan.obligations", return_value=[(recipe,keys)]) as groups:
            check_affine_compact_partition(Path("."))
            for changed in ([pressure], [pressure,symmetry,symmetry]):
                groups.return_value = [(recipe,changed)]
                with self.assertRaisesRegex(ValueError, "exactly once"):
                    check_affine_compact_partition(Path("."))
            groups.return_value = [(recipe[:-1]+("reflected",),keys)]
            with self.assertRaisesRegex(ValueError, "recipes differ"):
                check_affine_compact_partition(Path("."))

    def test_batch_coverage_rejects_missing_or_foreign_credit(self):
        identity = ("a"*40, "b"*40, "c"*40)
        symmetry = "symmetry.f9-stage-compact-v1"
        pressure = {"id": "p", "selectors": ["pressure.f9-stage-compact-v1", symmetry]}
        reflected = {"id": "r", "selectors": ["reflected.f9-stage-compact-v1"]}
        roots = [{"sha256": "manifest", "groups": [pressure, reflected]}]
        closed = {"checked": ["p","r"], "open": [], "terminal": []}
        valid = {"schema_version": 1, "candidate": identity, "groups": {"manifest": closed}}
        self.assertEqual(affine_batch_keys(valid, identity, roots),
                         {symmetry, pressure["selectors"][0], reflected["selectors"][0]})
        for axis in range(3):
            foreign = identity[:axis]+("d"*40,)+identity[axis+1:]
            with self.assertRaisesRegex(ValueError, "different candidate"):
                affine_batch_keys(valid | {"candidate":foreign}, identity, roots)
        for groups in ({}, {"manifest":closed, "foreign":closed},
                       {"manifest":closed | {"checked":["p","foreign"]}},
                       {"manifest":closed | {"checked":["p","p"]}}):
            with self.assertRaisesRegex(ValueError, "root assignment|omitted or added a group"):
                affine_batch_keys(valid | {"groups":groups}, identity, roots)
        with self.assertRaisesRegex(ValueError, "wrong profile"):
            changed_profile = [roots[0] | {"groups": [pressure | {"selectors":["pressure.f9-stage-v1"]}, reflected]}]
            affine_batch_keys(valid, identity, changed_profile)
        partial = {"checked": [], "open": ["p"], "terminal": ["r"]}
        self.assertEqual(affine_batch_keys(valid | {"groups": {"manifest":partial}}, identity, roots), set())
        wrong = {"committed": {"p": pressure["selectors"][:-1],
                               "r": [*reflected["selectors"], symmetry]}, "terminal": []}
        with self.assertRaisesRegex(ValueError, "different selector"):
            verified(roots[0], {0: wrong})

    def test_ordinary_shard_cannot_credit_shared_compact_keys(self):
        with TemporaryDirectory() as work:
            folder = Path(work)
            product = folder/"product"
            (product/"bin").mkdir(parents=True)
            (product/"bin/fv2d").write_bytes(b"test")
            (product/"revision.txt").write_text("revision")
            (folder/"revision.txt").write_text("revision")
            row = {"configuration": ["variant","muscl","vanleer","legacy","endpoints",
                                     "fe","fixed-dt","f9-stage-compact-v1","pressure"],
                   "declared": ["pressure.f9-stage-compact-v1"], "selectors": []}
            (folder/"coverage.jsonl").write_text(json.dumps(row)+"\n")
            with patch("f9_native_inventory.check_shard_artifact_digests"):
                with self.assertRaisesRegex(ValueError, "duplicated"):
                    observed_affine_shards(folder, product, batch_owns_compact=True)
