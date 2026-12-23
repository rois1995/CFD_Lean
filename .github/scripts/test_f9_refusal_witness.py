"""Negative controls at the original-refusal assignment and artifact interfaces."""

from copy import deepcopy
from fractions import Fraction

import json
from pathlib import Path
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from f9_test_support import add_f9_script_path

add_f9_script_path()

from check_f8_installed import word
from check_f9_installed import ROOT, canonical, digest_path
from f9_batch_cases import resolve_case
from f9_batch_evidence import observed, verify_checkpoint
from f9_batch_plan import REFUSAL_FAMILIES, initial, signed
from f9_nominal_campaign import case_for
from f9_nominal_campaign import cases, main
from f9_refusal_witness import EPO_MEAN_A15_SOURCE, EPO_MEAN_SOURCE
from f9_refusal_witness import capture_negative, check_epo_cell_factor, check_positive_data, density
from f9_refusal_witness import expected_negative, registry, verify_epo_mean_source


def representative(family, install):
    plans = (initial(ROOT,"b"*40,"a"*40,"c"*40,family,"",slot) for slot in range(32))
    manifest = next(plan for plan in plans if plan["groups"] and
                    any(".far-field." in key for key in plan["groups"][0]["selectors"]) and
                    ".segment." in plan["groups"][0]["selectors"][0])
    negative,positive = manifest["groups"][:2]
    (case, expected), = cases(negative["selectors"],install)
    assert expected==set(negative["selectors"])
    return manifest, negative, positive, case, registry(ROOT)[negative["pair"]]


class RefusalWitness(unittest.TestCase):
    def test_nominal_shards_keep_the_old_order_without_constructing_skipped_cases(self):
        chosen = [row for row in registry(ROOT).values()
                  if "credited_keys" in row and row["positive_case"]["schema_version"] == 1][:8]
        keys = {key for row in chosen for key in row["keys"]}
        baseline = list(cases(keys, ROOT))
        self.assertEqual(len(baseline), 8)
        stride = 3
        for start in range(stride):
            with self.subTest(start=start), patch("f9_nominal_campaign.case_for", wraps=case_for) as factory:
                result = list(cases(keys, ROOT, start=start, stride=stride))
                self.assertEqual(result, baseline[start::stride])
                self.assertEqual(factory.call_count, len(result))

    def test_epo_mean_diagnosis_rejects_a_changed_guard_path(self):
        relative = Path("CFDLean/Exec/FV/Contracts/EulerHO")
        with TemporaryDirectory() as work:
            target = Path(work)
            (target/relative).mkdir(parents=True)
            for name in EPO_MEAN_SOURCE:
                (target/relative/name).write_bytes((ROOT/relative/name).read_bytes())
            verify_epo_mean_source(target)
            changed = [name for name in EPO_MEAN_SOURCE if EPO_MEAN_SOURCE[name] != EPO_MEAN_A15_SOURCE[name]]
            original = "d54dfcdb42bc4bc4ce586681b512eaf1d8fc48ce"
            for name in changed:
                historical = subprocess.check_output(["git", "show", f"{original}:{relative/name}"], cwd=ROOT)
                (target/relative/name).write_bytes(historical)
                if name != changed[-1]:
                    with self.assertRaisesRegex(ValueError, "requires a new guard-path check"):
                        verify_epo_mean_source(target)
            verify_epo_mean_source(target)
            (target/relative/"EpoStage.lean").write_text("-- changed stage guard\n")
            with self.assertRaisesRegex(ValueError, "requires a new guard-path check"):
                verify_epo_mean_source(target)

    def test_epo_mean_receipt_binds_the_original_group_guard_and_binary(self):
        family = "nominal-refusal-stage"
        records = {row["archive_index"]: row for row in registry(ROOT).values()
                   if "mean_budget_diagnosis_sha256" in row}
        row, other = (records[index] for index in (12889, 19801))
        plans = (initial(ROOT,"b"*40,"a"*40,"c"*40,family,"",slot) for slot in range(32))
        plan = next(plan for plan in plans if any(group["pair"] == row["original_sha256"] for group in plan["groups"]))
        group = next(group for group in plan["groups"]
                     if group["pair"] == row["original_sha256"] and group["role"] == "negative")
        with TemporaryDirectory() as work:
            target = Path(work)
            (target/"bin").mkdir()
            binary = target/"bin/fv1d"
            binary.write_bytes(b"test-binary")
            case, full, *_ = resolve_case(target,family,group)
            negative, case_file = target/"negative-status.json", target/"case.json"
            case_file.write_bytes(canonical(case))
            executable = digest_path(binary)
            status = expected_negative(row,executable)
            evidence = {"selectors": full, "pair": group["pair"], "role": "negative",
                        "case_sha256": status["case_sha256"], "executable_sha256": executable,
                        "mean_budget_diagnosis_sha256": row["mean_budget_diagnosis_sha256"]}
            archive = target/"role.tar.gz"

            def audit(payload, binding):
                negative.write_bytes(canonical(payload))
                with tarfile.open(archive, "w:gz") as spool:
                    spool.add(negative, arcname=negative.name)
                    spool.add(case_file, arcname=case_file.name)
                return observed(target,plan,group,{"evidence": binding | {
                    "negative_status_sha256": digest_path(negative)}},archive)

            self.assertEqual(audit(status,evidence), {"selectors": group["selectors"], "controls": ["mean-over-budget"]})
            for label,payload,binding in (
                ("swapped", expected_negative(other,executable), evidence),
                ("guard", status, evidence | {"mean_budget_diagnosis_sha256": other["mean_budget_diagnosis_sha256"]}),
                ("binary", status | {"executable_sha256": "0"*64}, evidence),
            ):
                with self.subTest(label=label), self.assertRaises(AssertionError):
                    audit(payload, binding)

    def test_compressive_epo_controls_require_a_fractional_factor_at_cell_three(self):
        first = {"label": 0, "kind": "forward",
                 "epo_factors": [{"cell": 3, "factor": "1/2"}, {"cell": 4, "factor": "1/4"}]}
        run = {"steps": [{"stages": [first]}]}
        self.assertEqual(check_epo_cell_factor(run), Fraction(1, 2))
        for cell, other in (("0", "0"), ("1", "1"), ("1", "1/4")):
            first["epo_factors"][0]["factor"] = cell
            first["epo_factors"][1]["factor"] = other
            with self.subTest(cell=cell, other=other), self.assertRaisesRegex(AssertionError, "cell-3 EPO radial factor"):
                check_epo_cell_factor(run)

    def test_transfer_rounding_oracle_checks_the_prescribed_density_at_stage_time(self):
        row = next(row for row in registry(ROOT).values()
                   if row.get("recipe") == "advected-affine-subsonic-contact")
        case = row["positive_case"]
        faces = [Fraction(i, 8) for i in range(9)]
        initial = []
        for lo, hi in zip(faces[:-1], faces[1:], strict=True):
            rho = 1 + (lo + hi) / 64
            initial.append([word(float(value)) for value in (rho, rho / 4, 0, 2 + rho / 32)])
        time = Fraction(1, 4096)
        sample = {"field": "rho", "word": word(float(1 - time / 128))}
        node = {"point_words": [word(0), word(0)], "realized": {"samples": [sample]}}
        stage = {"kind": "forward", "time_word": word(float(time)), "boundary": [{"nodes": [node]}]}
        run = {"mesh": {"line_faces": [word(float(x)) for x in faces]},
               "initial_words": initial, "steps": [{"stages": [stage]}]}
        check_positive_data(row, case, run)
        sample["word"] = word(1)
        with self.assertRaisesRegex(ValueError, "prescribed refusal witness field"):
            check_positive_data(row, case, run)

    def test_wall_datum_rejects_prescribed_density(self):
        row = next(row for row in registry(ROOT).values() if row["recipe"] == "quartic_line_original_wall")
        case = row["positive_case"]
        mesh = case["mesh"]
        n = mesh["cells"]
        faces = [Fraction(0)]
        for width in mesh.get("grading", {}).get("values", [Fraction(1, n)] * n):
            faces.append(faces[-1] + Fraction(width))
        initial_words = []
        for lo, hi in zip(faces[:-1], faces[1:], strict=True):
            x = (lo + hi) / 2
            rho = 1 + (x + x**2 + x**4) / 32
            initial_words.append([word(float(rho)), word(0), word(0), word(2)])
        node = {"point_words": [word(0), word(0)], "realized": {"samples": []}}
        stage = {"kind": "forward", "time_word": word(0), "boundary": [{"nodes": [node]}]}
        run = {"mesh": {"line_faces": [word(float(x)) for x in faces]},
               "initial_words": initial_words, "steps": [{"stages": [stage]}]}
        check_positive_data(row, case, run)
        node["realized"]["samples"] = [{"field": "rho", "word": word(1)}]
        with self.assertRaisesRegex(AssertionError, "wall witness read prescribed data"):
            check_positive_data(row, case, run)

    def test_shard25_symmetry_remains_required_by_the_noncredit_owner(self):
        family = "nominal-refusal-stage"
        row = next(row for row in registry(ROOT).values()
                   if "credited_keys" in row and row["credited_keys"] != row["keys"])
        plans = (initial(ROOT, "b"*40, "a"*40, "c"*40, family, "", slot) for slot in range(32))
        group = next(group for plan in plans for group in plan["groups"]
                     if group["pair"] == row["original_sha256"] and group["role"] == "positive")
        self.assertEqual(group["selectors"], row["credited_keys"])
        case, declared, *_ = resolve_case(ROOT, family, group)
        self.assertEqual(case, row["positive_case"])
        self.assertEqual(declared, row["keys"])
        self.assertTrue(any(".symmetry." in key for key in set(declared) - set(group["selectors"])))
        with self.assertRaises(AssertionError):
            resolve_case(ROOT, family, group | {"selectors": declared})

    def test_negative_archive_identity_and_role_are_checked_in_both_profiles(self):
        for family in REFUSAL_FAMILIES:
            with self.subTest(family=family), TemporaryDirectory() as work:
                tmp = Path(work)
                (tmp/"bin").mkdir()
                binary=tmp/"bin/fv1d"
                binary.write_bytes(b"test-binary")
                manifest,negative,_,case,row = representative(family,tmp)
                target=tmp/"receipt"
                target.mkdir()
                status=expected_negative(row,digest_path(binary))
                expected={"selectors":negative["selectors"], "pair":negative["pair"], "role":"negative",
                          "case_sha256":status["case_sha256"],"executable_sha256":status["executable_sha256"]}
                archive=target/f'{negative["id"]}.tar.gz'

                def receipt(payload, case_input, evidence, *, include_status=True, forge=False):
                    (tmp/"case.json").write_bytes(canonical(case_input))
                    sealed_status=tmp/"negative-status.json"
                    sealed_status.write_bytes(canonical(payload))
                    with tarfile.open(archive,"w:gz") as spool:
                        spool.add(tmp/"case.json",arcname="case.json")
                        if include_status:
                            spool.add(sealed_status,arcname=sealed_status.name)
                    identity = negative["id"]
                    record=target/f"{identity}.json"
                    native=evidence|{"negative_status_sha256":digest_path(sealed_status)}
                    record.write_bytes(canonical(signed({"manifest_sha256":manifest["sha256"],"group":identity,
                        "archive_sha256":digest_path(archive),"status":"committed","phase":"recipient",
                        "command_exit":0,"native":"verified","recipient":"checked","evidence":native})))
                    wanted = "0"*64 if forge else digest_path(record)
                    (target/"checkpoint.json").write_bytes(canonical(signed({"manifest_sha256":manifest["sha256"],
                        "number":0,"receipts":[[identity,wanted]]})))
                    return verify_checkpoint(tmp,manifest,target)

                self.assertEqual(receipt(status,case,expected)[0],
                                 {negative["id"]:{"selectors":negative["selectors"],"controls":[]}})
                foreign_profile = ("f9-stage-v1" if case["evidence"]["kind"].endswith("compact-v1")
                                   else "f9-stage-compact-v1")
                for name,payload,datum,evidence,options in (
                        ("swapped role",status,case,expected|{"role":"positive"},{}),
                        ("swapped profile",status|{"native":status["native"]|{"kind":foreign_profile}},case,expected,{}),
                        ("wrong refusal",status|{"native":status["native"]|{"reason":"changed"}},case,expected,{}),
                        ("missing refusal",status,case,expected,{"include_status":False}),
                        ("wrong exit",status|{"exit_code":3},case,expected,{}),
                        ("wrong case",status,case|{"scheme":{}},expected,{}),
                        ("wrong binary",status|{"executable_sha256":"0"*64},case,expected,{}),
                        ("forged receipt",status,case,expected,{"forge":True})):
                    with self.subTest(mutation=name), self.assertRaises((AssertionError,ValueError)):
                        receipt(payload,datum,evidence,**options)

    def test_positive_profile_and_prescribed_word_changes_are_rejected(self):
        for family in REFUSAL_FAMILIES:
            with self.subTest(family=family), TemporaryDirectory() as work:
                tmp=Path(work)
                (tmp/"bin").mkdir()
                binary=tmp/"bin/fv1d"
                binary.write_bytes(b"test-binary")
                manifest,_,positive,_,row=representative(family,tmp)
                case=row["positive_case"]
                profile=case["evidence"]["kind"]
                foreign = "f9-stage-v1" if profile.endswith("compact-v1") else "f9-stage-compact-v1"
                (tmp/"case.json").write_bytes(canonical(case))
                (tmp/"f9-trace.json").write_bytes(canonical({"kind":foreign}))
                archive=tmp/"positive.tar.gz"
                with tarfile.open(archive,"w:gz") as spool:
                    spool.add(tmp/"case.json",arcname="case.json")
                    spool.add(tmp/"f9-trace.json",arcname="run/f9-trace.json")
                evidence={"pair":positive["pair"],"role":"positive","executable_sha256":digest_path(binary),
                          "case_sha256":row["positive_sha256"]}
                with self.assertRaisesRegex(AssertionError,"profile differs"):
                    observed(tmp,manifest,positive,{"evidence":evidence},archive)
                faces=[Fraction(0)]
                widths=case["mesh"]["grading"].get("values") or [Fraction(1,case["mesh"]["cells"])]*case["mesh"]["cells"]
                for width in widths:
                    faces.append(faces[-1]+Fraction(width))
                initial_words=[]
                for lo,hi in zip(faces[:-1],faces[1:],strict=True):
                    rho=density(row["recipe"],(lo+hi)/2,Fraction(0),Fraction(0),exterior=False)
                    initial_words.append([word(float(x)) for x in (rho,rho/4,0,2+rho/32)])
                sample={"field":"rho","word":word(1.0)}
                stage={"kind":"forward","time_word":word(0.0),"boundary":[{"nodes":[
                    {"point_words":[word(0.0),word(0.0)],"realized":{"samples":[sample]}}]}]}
                run={"mesh":{"line_faces":[word(float(x)) for x in faces]},
                     "initial_words":initial_words,"steps":[{"stages":[stage]}]}
                check_positive_data(row,case,run)
                sample["word"]=word(1.25)
                with self.assertRaisesRegex(ValueError,"prescribed refusal witness field"):
                    check_positive_data(row,case,run)

    def test_producer_observed_refusal_and_redirect_are_checked(self):
        for family in REFUSAL_FAMILIES:
            with self.subTest(family=family), TemporaryDirectory() as work:
                tmp=Path(work)
                (tmp/"bin").mkdir()
                (tmp/"bin/fv1d").write_bytes(b"test-binary")
                _,negative,_,case,row=representative(family,tmp)
                keys=negative["selectors"]
                with patch("f9_refusal_witness.invoke",return_value=(2,row["expected_status"])):
                    capture_negative(tmp,tmp,case,row,keys)
                with patch("f9_refusal_witness.invoke",return_value=(3,row["expected_status"])):
                    with self.assertRaisesRegex(ValueError,"frozen refusal"):
                        capture_negative(tmp,tmp,case,row,keys)
                with patch("f9_refusal_witness.invoke",return_value=(2,row["expected_status"]|{"fe_label":99})):
                    with self.assertRaisesRegex(ValueError,"frozen refusal"):
                        capture_negative(tmp,tmp,case,row,keys)
                altered=deepcopy(case)
                altered["model"]["gamma"]=1.625
                key_file=tmp/"keys.json"
                key_file.write_bytes(canonical(keys))
                argv=["campaign","--install",str(tmp),"--keys",str(key_file),"--receipts",str(tmp/"output"),
                      "--shard-count","1","--shard-index","0","--batch-owns-refusal-pairs"]
                with patch.object(sys,"argv",argv),patch("f9_nominal_campaign.cases",return_value=[(altered,set(keys))]):
                    with patch("f9_nominal_campaign.verify_case") as verify:
                        with self.assertRaisesRegex(ValueError,"different original datum"):
                            main()
                        verify.assert_not_called()
