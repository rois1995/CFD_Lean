"""Check the frozen installed assignment and retry accounting."""

from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
from subprocess import CompletedProcess
import re
import tarfile
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from f9_test_support import add_f9_script_path

add_f9_script_path()

from f9_amendment_inventory import check_affine_compact_partition
from f9_batch_indices import reconcile, records, verified
from f9_batch_metadata import artifacts_by_id, audit_scope, published_checkpoints, stable_pages
from f9_batch_plan import MUSCL_FAMILIES, NOMINAL_MUSCL_FAMILIES, PRODUCER_MUSCL_FAMILIES, REFUSAL_FAMILIES, canonical, initial, nominal_partition, nominal_refusal_partition, obligations, retry, signed, verified_pair_keys
from f9_native_inventory import affine_batch_keys, observed_affine_shards


class BatchPlan(unittest.TestCase):
    def test_native_nominal_partition(self):
        root=Path(__file__).resolve().parents[2]
        shard=[initial(root,"b"*40,"a"*40,"c"*40,"nominal","",i) for i in range(32)]
        groups=[group for manifest in shard for group in manifest["groups"]]
        self.assertEqual(len(groups), 53038)
        pairs = {family: [initial(root, "b"*40, "a"*40, "c"*40, family, "", i)
                          for i in range(32)] for family in NOMINAL_MUSCL_FAMILIES}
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

    def test_producer_pair_partition_preserves_source_credit_and_full_validation(self):
        from f9_batch_cases import resolve_case

        root = Path(__file__).resolve().parents[2]
        identity = ("b"*40, "a"*40, "c"*40)
        old = obligations(root, "producer", "")
        counts = {family: 0 for family in PRODUCER_MUSCL_FAMILIES}
        for slot in range(64):
            plain = initial(root, *identity, "producer", "", slot)["groups"]
            original_keys = {key for _, keys in old[slot::64] for key in keys}
            moved = set()
            for family, suffix in PRODUCER_MUSCL_FAMILIES.items():
                tasks = initial(root, *identity, family, "", slot)["groups"]
                complete = verified_pair_keys(tasks, {task["id"] for task in tasks}, unique_selectors=True)
                self.assertEqual(len({task["id"] for task in tasks}), len(tasks))
                counts[family] += len(complete)
                for task in tasks:
                    self.assertTrue(set(task["selectors"]) <= set(task["validation_selectors"]))
                    self.assertEqual(len(task["validation_selectors"])-len(task["selectors"]),
                                     int(task["recipe"][2] == "reflected"))
                    self.assertTrue(all(key.endswith(suffix) for key in task["selectors"]))
                    if len(task["validation_selectors"]) > len(task["selectors"]):
                        with self.assertRaises(AssertionError):
                            resolve_case(root, family, task | {"validation_selectors": task["selectors"]})
                current = {key.removesuffix(suffix)+".f9-stage-compact-v1" for key in complete}
                if moved:
                    self.assertEqual(current, moved)
                moved = current
            plain_keys = {key for task in plain for key in task["selectors"]}
            self.assertFalse(plain_keys & moved)
            self.assertEqual(plain_keys | moved, original_keys)
        self.assertEqual(counts, {"producer-muscl": 3840, "producer-muscl-stage": 3840})

    def test_pilot_manifest_checks_frozen_subset_and_role_order(self):
        from f9_batch_shard import validate_manifest
        from f9_muscl_activity import producer_registry

        root = Path(__file__).resolve().parents[2]
        family = "producer-muscl-stage"
        manifest = initial(root, "b"*40, "a"*40, "c"*40, family, "", 0)
        tasks = manifest["groups"][:2]
        row = producer_registry(root)[tasks[0]["pair"]]
        selection = {key: value for key, value in row.items() if not key.endswith("_case")}
        selection_bytes = canonical(selection) + b"\n"
        body = {key: value for key, value in manifest.items() if key not in {"sha256", "groups"}}
        pilot = signed(body | {"groups": tasks})
        with TemporaryDirectory() as work:
            frozen = Path(work)/"selection.jsonl"
            frozen.write_bytes(selection_bytes)
            with self.assertRaisesRegex(ValueError, "native census"):
                validate_manifest(root, pilot)
            with self.assertRaisesRegex(ValueError, "frozen pin"):
                validate_manifest(root, pilot, frozen)
            with patch("f9_batch_shard.PILOT_SELECTION_SHA256", sha256(selection_bytes).hexdigest()):
                validate_manifest(root, pilot, frozen)
                with self.assertRaisesRegex(ValueError, "native census"):
                    validate_manifest(root, signed(body | {"groups": tasks[::-1]}), frozen)
                with self.assertRaisesRegex(ValueError, "frozen census"):
                    validate_manifest(root, signed(body | {"groups": manifest["groups"][2:4]}), frozen)
                with self.assertRaisesRegex(ValueError, "exactly two roles"):
                    validate_manifest(root, signed(body | {"groups": tasks[:1]}), frozen)

    def test_refusal_capture_failure_preserves_original_driver_output(self):
        from check_f9_installed import invoke

        completed = CompletedProcess([], 3, "malformed output", "driver stderr")

        def failed_capture(exit_code, stdout):
            self.assertEqual((exit_code, stdout), (3, "malformed output"))
            raise OSError("no sidecar")

        with patch("check_f9_installed.subprocess.run", return_value=completed):
            with self.assertRaisesRegex(ValueError, "case.json: exit 3: malformed outputdriver stderr") as raised:
                invoke(Path("fv1d"), Path("."), Path("case.json"), capture_refusal=failed_capture)
        self.assertIsInstance(raised.exception.__cause__, OSError)

    def test_producer_word_oracle_and_one_bit_mutants(self):
        from check_f8_installed import word
        from check_f9_installed import decoded
        from f9_muscl_activity import PRODUCER_ORACLE_SHA256, check_initial_state, geometric_companion_centres, producer_registry

        root = Path(__file__).resolve().parents[2]
        oracle = root/"specifications/fixtures/f09/producer-muscl-companion-word-oracle.json"
        self.assertEqual(sha256(oracle.read_bytes()).hexdigest(), PRODUCER_ORACLE_SHA256)
        for producer, data in json.loads(oracle.read_bytes()).items():
            rows = data["rows"]
            for speed in ("0", "1/4", "2"):
                case = next(row["companion_case"] for row in producer_registry(root).values()
                            if row["producer"] == producer
                            and Fraction(row["companion_case"]["initial_condition"]["fields"]["vx"]) == Fraction(speed))
                run = {"mesh": {"centres": [[row["center_word"], "0"] for row in rows]},
                       "initial_words": [row["expected_initial_words_by_velocity"][speed] for row in rows]}
                check_initial_state("companion", case, run, producer=producer)
                if producer != "geometric-graded":
                    continue
                self.assertEqual([word(float(x)) for x in geometric_companion_centres(case)],
                                 [row["center_word"] for row in rows])
                moved = deepcopy(run)
                moved["mesh"]["centres"][1][0] = str(int(moved["mesh"]["centres"][1][0]) ^ 1)
                with self.assertRaisesRegex(AssertionError, "paired producer centre"):
                    check_initial_state("companion", case, moved, producer=producer)
                for component in ((0, 3) if speed == "0" else (0, 1, 3)):
                    changed = deepcopy(run)
                    changed["initial_words"][1][component] = str(int(changed["initial_words"][1][component]) ^ 1)
                    with self.assertRaisesRegex(AssertionError, "paired initial state"):
                        check_initial_state("companion", case, changed, producer=producer)
                self.assertTrue(all(Fraction(decoded(row["rho_word"])) !=
                                    1+(Fraction(decoded(row["center_word"]))+Fraction(decoded(row["center_word"]))**2)/16
                                    for row in rows))

    def test_activity_mutation_rejected_for_both_roles_consumers(self):
        from check_f8_installed import word
        from f9_muscl_activity import check_activity, companion_initial_state, identity, producer_registry

        root = Path(__file__).resolve().parents[2]
        for profile in ("f9-stage-v1", "f9-stage-compact-v1"):
            binding = next(row for row in producer_registry(root).values()
                           if row["producer"] == "widths-equal" and row["profile"] == profile
                           and row["recipe"][2] == "reflected" and row["recipe"][8] == "fixed-dt")
            for producer in (None, "widths-equal"):
                with self.subTest(profile=profile, producer=producer):
                    case = deepcopy(binding["companion_case"])
                    if producer is None:
                        case["mesh"].pop("grading")
                    keys = [key.split("|",1)[1] for key in binding["role_validation_selectors"]]
                    speed = Fraction(case["initial_condition"]["fields"]["vx"])
                    centres = [Fraction(2*i+1,16) for i in range(8)]
                    words = [[word(float(q)) for q in companion_initial_state(x, speed, identity)] for x in centres]
                    transfer = {"factor":"1","high":{"status":"available",
                                 "node_records":[{"regime":"slip-wall-reflected","fields":[],"site_word_pairs":["0","0"]},
                                                 {"regime":"symmetry","fields":[],"site_word_pairs":["0","0"]}]},
                                "applied_transfer_words":["1"],"low":{"status":"available","transfer_words":["0"],
                                                                     "node_records":[]}}
                    dt = word(case["time"]["dt"])
                    mesh = {"line_faces":[word(i/8) for i in range(9)],
                            "centres":[[word(float(x)),"0"] for x in centres]}
                    stage = {"kind":"forward","label":0,"time_word":"0","input_words":words,
                             "output_words":words,"cell_rate_words":[word(1.0)]*8,
                             "boundary":[{"nodes":[{"realized":{"samples":[]},"point_words":["0","0"]}]}],
                             "column_samples":[[{"left_words":["1"],"right_words":["2"]}]],
                             "row_samples":[],"reconstruction_blend":{"selection_reason":"all-high",
                                "interior":[],"boundary":[transfer]}}
                    run = {"initial_words":words,"final_words":words,"mesh":mesh,"reference_volumes":["1/8"]*8,
                           "t_final_word":dt,"reconstruction_blend_plans":[],
                           "steps":[{"time_word":"0","dt_word":dt,"next_time_word":dt,"stages":[stage]}]}
                    trace = {"kind":profile, "run":run}
                    check_activity("companion", case, trace, keys, producer=producer)
                    transfer["applied_transfer_words"] = transfer["low"]["transfer_words"]
                    with self.assertRaisesRegex(AssertionError, "a required branch has no high-order visit"):
                        check_activity("companion", case, trace, keys, producer=producer)
                    if producer:
                        with self.assertRaisesRegex(AssertionError, "paired producer grading"):
                            check_activity("companion", case, trace, keys, producer="widths-graded")

    def test_producer_terminal_receipt_preserves_role_and_stays_open(self):
        from f9_batch_cases import resolve_case
        from f9_batch_evidence import check_producer_terminal
        from f9_muscl_activity import producer_refusal, producer_registry

        root = Path(__file__).resolve().parents[2]
        with TemporaryDirectory() as work:
            target = Path(work)
            (target/"bin").mkdir()
            binary = target/"bin"/"fv1d"
            binary.write_bytes(b"fixture executable")
            for family, suffix in PRODUCER_MUSCL_FAMILIES.items():
                manifest = initial(root, "b"*40, "a"*40, "c"*40, family, "", 0)
                tasks = manifest["groups"][:2]
                self.assertEqual({group["role"] for group in tasks}, {"original", "companion"})
                status = {"kind":suffix[1:],"status":"refused","guarantee":False,"schema_version":1,
                          "reason":"entropy-budget-exceeded","step":0,"fe_label":0,"incidence":0}
                stdout = canonical(status).decode() + "\n"
                for group in tasks:
                    case, *_ = resolve_case(target, family, group)
                    row = producer_registry(root)[group["pair"]]
                    receipt = producer_refusal(case, row, group["role"], binary, 2, stdout)
                    (target/"case.json").write_bytes(canonical(case))
                    archive_path = target/"terminal.tar.gz"
                    error = f"ValueError: case.json: exit 2: {stdout}"
                    for replacement in (receipt, receipt | {"companion_sha256":"0"*64},
                                        receipt | {"executable_sha256":"0"*64},
                                        receipt | {"role":"foreign"}, None):
                        sidecar = target/"producer-muscl-refusal.json"
                        with tarfile.open(archive_path, "w:gz") as archive:
                            archive.add(target/"case.json", arcname="case.json")
                            if replacement is not None:
                                sidecar.write_bytes(canonical(replacement))
                                archive.add(sidecar, arcname=sidecar.name)
                        if replacement == receipt:
                            check_producer_terminal(target, family, group, archive_path, error)
                        else:
                            with self.assertRaises(AssertionError):
                                check_producer_terminal(target, family, group, archive_path, error)
                self.assertEqual(verified_pair_keys(tasks, set()), set())
                child = retry(signed({k:v for k,v in manifest.items() if k != "sha256"} | {"groups":tasks}),
                              set(), {task["id"] for task in tasks})
                self.assertEqual(child, [])

    def test_producer_pair_rejects_foreign_label_or_missing_profile(self):
        from f9_batch_cases import resolve_case
        from f9_batch_plan import SHARDS

        root = Path(__file__).resolve().parents[2]
        for family in PRODUCER_MUSCL_FAMILIES:
            examples = {}
            for slot in range(SHARDS[family]):
                manifest = initial(root, "b"*40, "a"*40, "c"*40, family, "", slot)
                for group in manifest["groups"]:
                    examples.setdefault(group["recipe"][-1], group)
            self.assertEqual(len(examples), 5)
            for producer, group in examples.items():
                with self.subTest(family=family, producer=producer):
                    resolve_case(None, family, group)
                    invented = list(group["recipe"])
                    invented[-1] = "foreign-producer"
                    with self.assertRaises(AssertionError):
                        resolve_case(None, family, group | {"recipe": invented})
                    missing = [key.rsplit(".", 1)[0] for key in group["validation_selectors"]]
                    with self.assertRaises(AssertionError):
                        resolve_case(None, family, group | {"validation_selectors": missing})

    def test_rounded_companion_rejects_rehashed_exterior_word(self):
        from check_f8_installed import word
        from check_f9_compact import digest
        from f9_muscl_activity import check_companion_fields, producer_registry, round_binary64

        root = Path(__file__).resolve().parents[2]
        case = next(row["companion_case"] for row in producer_registry(root).values()
                    if row["producer"] == "geometric-graded" and row["recipe"][2] == "far-field")
        field = {"field": "rho", "word": word(9/8)}
        node = {"site_word_pairs": [word(1.0), word(0.0)], "fields": [field]}
        endpoint = {"status": "available", "node_records": [node]}
        stage = {"time_word": word(0.0), "boundary": [],
                 "reconstruction_blend": {"boundary": [{"low": endpoint, "high": deepcopy(endpoint)}]}}
        check_companion_fields(case, stage, round_word=round_binary64)
        original_hash = digest(stage)
        field["word"] = str(int(field["word"]) ^ 1)
        rehashed = {"stage": stage, "stage_sha256": digest(stage)}
        self.assertNotEqual(rehashed["stage_sha256"], original_hash)
        with self.assertRaisesRegex(AssertionError, "companion exterior field"):
            check_companion_fields(case, rehashed["stage"], round_word=round_binary64)

    def test_producer_compact_rejects_rehashed_wrong_face_order(self):
        from check_f9_compact import KIND, checked_batch_steps, digest, projected_steps
        from check_f9_installed import digest_path
        from f9_muscl_activity import producer_registry

        root = Path(__file__).resolve().parents[2]
        with TemporaryDirectory() as work:
            folder = Path(work)
            executable, config, expanded = (folder/name for name in ("fv1d", "case.json", "batch.json"))
            executable.write_bytes(b"fixture executable")
            for producer in {row["producer"] for row in producer_registry(root).values()}:
                case = next(row["companion_case"] for row in producer_registry(root).values()
                            if row["producer"] == producer and row["profile"] == KIND)
                config.write_bytes(canonical(case))
                mesh = {"inside": [{}, {}], "outside": []}
                stage = {"input_words": ["0"], "output_words": ["1"], "label": 0, "kind": "forward",
                         "time_word": "0", "cell_rate_words": ["0"], "mean_entropy_ledger": {},
                         "interior": [{"face": 0, "transfer_words": ["1"]}, {"face": 1, "transfer_words": ["2"]}],
                         "boundary": []}
                step = {"step": 0, "time_word": "0", "dt_word": "1", "next_time_word": "1", "components": [],
                        "stages": [stage], "reconstruction_blend_total": {}}
                run = {"mesh": mesh, "mesh_sha256": digest(mesh), "case_sha256": digest_path(config),
                       "executable_sha256": digest_path(executable), "correction": "blend-reconstruction",
                       "initial_words": ["0"], "final_words": ["1"], "steps": [step]}
                run = run | {"steps": projected_steps(run)}
                native = {"kind": KIND, "schema_version": 1, "trace_sha256": digest(run), "run": run}
                for malformed in (False, True):
                    candidate = deepcopy(step)
                    if malformed:
                        candidate["stages"][0]["interior"].reverse()
                    scope = {key: run[key] for key in ("mesh_sha256", "case_sha256", "executable_sha256")}
                    verified = {"status": "verified", "level": "binary64-replay", "guarantee": False,
                                "schema_version": 1}
                    batch = verified | scope | {"kind": "f9-stage-expanded-batch-v1", "trace_sha256": digest(run),
                                               "step_count": 1, "steps": [
                                                   {"step_index": 0, "step": candidate, "step_sha256": digest(candidate)}]}
                    expanded.write_bytes(canonical(batch) + b"\n")
                    command = verified | {"kind": KIND, "batch": str(expanded), "batch_sha256": digest(batch)}
                    if malformed:
                        with self.assertRaises(AssertionError):
                            checked_batch_steps(command, native, config, executable, expanded)
                    else:
                        self.assertEqual(checked_batch_steps(command, native, config, executable, expanded), [step])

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
