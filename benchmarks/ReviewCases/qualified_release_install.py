"""Private-install policy fixtures and optional exact native runtime smoke."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from datetime import datetime, timedelta, timezone
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
import install_qualified_release as installer
import qualified_release as package


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(package.canonical_json(value))


def utc(delta):
    return (datetime.now(timezone.utc) + delta).strftime("%Y-%m-%dT%H:%M:%SZ")


def authority(work, name="fixture"):
    key = work / name
    subprocess.run(["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", key], check=True)
    principal = f"{name}@cfdlean-test"
    signers = work / f"{name}.allowed_signers"
    signers.write_text(principal + " " + key.with_suffix(".pub").read_text())
    return key, (signers, principal, None)


def sign(bundle, key, namespace=installer.NAMESPACE):
    signed = subprocess.run(["ssh-keygen", "-Y", "sign", "-q", "-f", key, "-n", namespace],
                            input=(bundle / "manifest.json").read_bytes(), check=True, capture_output=True)
    (bundle / "manifest.sig").write_bytes(signed.stdout)


def fixture_payload(root, version, marker, stage="draft"):
    for path in package.BINARIES | package.required_context_files(stage):
        fixture = root / path
        fixture.parent.mkdir(parents=True, exist_ok=True)
        fixture.write_text(f"isolated qualification test fixture {path} {marker}\n")
    source = {"version": version, "stage": stage, "commit": "a" * 40, "tree": "b" * 40,
              "tag": version if stage == "tagged" else None,
              "tag_object": "c" * 40 if stage == "tagged" else None}
    write_json(root / "metadata/source.json", source)
    binary = package.sha256(root / "bin/fv1d")
    records, hashes = {}, {}
    for method in (package.FP3, package.MUSCL, package.WENO):
        fp3 = method == package.FP3
        payload = {
            "schema_version": 1, "executable_sha256": binary, "method": "ssprk3" if fp3 else method,
            "checker_theorem": package.FP3_THEOREM if fp3 else package.HO64_THEOREMS[method],
            "scientific_revision": package.FP3_PIN if fp3 else package.HO64_PIN, "target": package.TARGET,
            "lean_toolchain": package.TOOLCHAIN, "compiler_sha256": "1" * 64, "runtime_sha256": "2" * 64,
            "compiler_flags": package.FLAGS,
        }
        record = root / package.record_paths(method, binary)[0]
        write_json(record, payload)
        records[method] = payload
        hashes[method] = package.sha256(record)
    fp3_result = {"status": "accepted", "prefixes": [1, 2, 3, 4, 5],
                  "native_qualification": hashes[package.FP3]}
    samples = [{"phase": "fixture"}]
    environment = {key: records[package.FP3][key] for key in
                   ("target", "compiler_flags", "compiler_sha256", "runtime_sha256")}
    write_json(root / "metadata/environment.json", environment)
    write_json(root / "metadata/runtime-environment.json", samples)
    write_json(root / "replay/fp3/replay.json",
               {"fixture_qualification": records[package.FP3], "executable_sha256": binary,
                "scientific_revision": package.FP3_PIN, "qualification_sha256": hashes[package.FP3],
                "controls": list(range(20)), "environment_samples": samples,
                "common_ssprk3": {key: {"results": {"a-priori": fp3_result}} for key in ("internal", "external")}})
    write_json(root / "replay/ho64/replay.json",
               {"commit": source["commit"], "tree": source["tree"], "executable_sha256": binary,
                "scientific_revisions": dict.fromkeys(package.HO64_THEOREMS, package.HO64_PIN),
                "qualification_sha256": {name: hashes[name] for name in package.HO64_THEOREMS},
                "replays": {f"{name}: {case}": {"method": name, "status": "accepted", "prefixes": [1],
                                              "executable_sha256": binary, "scientific_revision": package.HO64_PIN,
                                              "checker_theorem": checker, "qualification_sha256": hashes[name]}
                            for name, checker in package.HO64_THEOREMS.items()
                            for case in ("smooth/8", "extrema/8", "exact rational stage enclosure")}})
    for route, (program, _, theorem_id, count) in package.MD64_ROUTES.items():
        binary_hash = package.sha256(root / f"bin/{program}")
        for scheme in package.RECONSTRUCTIONS:
            directory = root / f"replay/md64/{route}/{scheme}"
            case_hash = package.sha256(directory / "case.json")
            trace = directory / "native.json"
            write_json(trace, {"executable_sha256": binary_hash, "reconstruction": scheme, "case_sha256": case_hash})
            write_json(directory / "checked.json",
                       {"checker_theorem": f"CFDLean.Exec.FV.Contracts.Multidimensional.certify{theorem_id}Step_sound",
                        "status": "certified", "executable_sha256": binary_hash, "case_sha256": case_hash,
                        "trace_sha256": package.sha256(trace), "prefixes": [{"slots": list(range(6))}] * count,
                        "precision": 1024 if scheme == "weno-js5" else 160})
    return binary


class PolicyTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="cfdlean-install-tests-")
        self.addCleanup(self.temporary.cleanup)
        self.work = Path(self.temporary.name)
        self.root = self.work / "root"
        self.root.mkdir()
        self.key, self.signer = authority(self.work)
        self.first, self.first_bin = self.bundle("v0.4.0", "first")
        self.second, self.second_bin = self.bundle("v0.4.1", "second")
        self.store = self.root / installer.STORE

    def bundle(self, version, marker):
        payload, output = self.work / f"payload-{marker}", self.work / f"bundle-{marker}"
        binary = fixture_payload(payload, version, marker)
        package.pack(payload, output, utc(timedelta(days=-1)), utc(timedelta(days=1)))
        sign(output, self.key)
        return output, binary

    def install(self, bundle=None):
        return installer.install(bundle or self.first, self.root, self.signer)

    def test_install_upgrade_rollback_and_withdraw(self):
        version_one = self.install()
        self.assertEqual(self.install(), version_one)
        version_two = self.install(self.second)
        self.assertEqual(installer.active_digest(self.store), version_two)
        self.assertNotEqual(self.first_bin, self.second_bin)
        with self.assertRaisesRegex(package.QualificationError, "downgrade"):
            self.install()
        self.assertEqual(installer.rollback(self.root, version_one, self.signer), version_one)
        self.assertEqual(package.sha256(self.store / "current/bin/fv1d"), self.first_bin)
        self.assertEqual(len(installer.withdraw(self.root, self.second_bin)), 3)
        self.assertEqual(installer.withdraw(self.root, self.second_bin), [])
        with self.assertRaisesRegex(package.QualificationError, "withdrawn or missing"):
            installer.rollback(self.root, version_two, self.signer)
        self.assertEqual(installer.active_digest(self.store), version_one)

    def test_missing_wrong_and_revoked_signatures(self):
        signature = self.first / "manifest.sig"
        signature.unlink()
        with self.assertRaises(FileNotFoundError):
            self.install()
        sign(self.first, self.key, "unrelated-namespace")
        with self.assertRaisesRegex(package.QualificationError, "not authorized"):
            self.install()
        outsider, _ = authority(self.work, "outsider")
        sign(self.first, outsider)
        with self.assertRaisesRegex(package.QualificationError, "not authorized"):
            self.install()
        sign(self.first, self.key)
        revocations = self.work / "revoked"
        revocations.write_bytes(self.key.with_suffix(".pub").read_bytes())
        with self.assertRaisesRegex(package.QualificationError, "not authorized"):
            installer.install(self.first, self.root, (*self.signer[:2], revocations))
        self.assertIsNone(installer.active_digest(self.store))

    def test_draft_is_rejected_before_production_lock(self):
        with patch.object(installer, "installation_lock") as lock:
            with self.assertRaisesRegex(package.QualificationError, "draft package refused"):
                installer.install(self.first, Path("/"), self.signer)
            lock.assert_not_called()

    def test_concurrent_first_install(self):
        with ThreadPoolExecutor(max_workers=6) as pool:
            selected = list(pool.map(lambda _: self.install(), range(6)))
        self.assertEqual(len(set(selected)), 1)
        self.assertEqual(installer.active_digest(self.store), selected[0])
        self.assertEqual(package.sha256(self.store / "current/bin/fv1d"), self.first_bin)

    def test_install_rechecks_expiry_during_lock_wait_and_staging(self):
        original_lock = installer.installation_lock
        original_verify = installer.verify_payload
        instant = datetime.now(timezone.utc)
        now = instant

        class Clock:
            @staticmethod
            def now(_zone):
                return now

        @contextmanager
        def delayed_lock(root):
            nonlocal now
            with original_lock(root) as store:
                now += timedelta(days=2)
                yield store

        def delayed_staging(payload, manifest):
            nonlocal now
            original_verify(payload, manifest)
            now += timedelta(days=2)

        for name, substitute in (("installation_lock", delayed_lock),
                                 ("verify_payload", delayed_staging)):
            with self.subTest(stage=name):
                now = instant
                with patch.object(installer, "datetime", Clock), patch.object(installer, name, substitute):
                    with self.assertRaisesRegex(package.QualificationError, "validity interval"):
                        self.install()
                self.assertIsNone(installer.active_digest(self.store))
                for method in (package.FP3, package.MUSCL, package.WENO):
                    record = self.root / package.record_paths(method, self.first_bin)[1]
                    self.assertFalse(record.exists())

    def test_expired_and_modified_manifest(self):
        path = self.first / "manifest.json"
        value = package.read_json(path)
        value["expires"] = utc(timedelta(hours=-1))
        write_json(path, value)
        with self.assertRaisesRegex(package.QualificationError, "not authorized"):
            self.install()
        sign(self.first, self.key)
        with self.assertRaisesRegex(package.QualificationError, "validity interval"):
            self.install()

    def test_refused_conflict_has_no_package_writes(self):
        version_one = self.install()
        destination = self.root / package.record_paths(package.WENO, self.second_bin)[1]
        destination.write_bytes(b"existing different bytes")
        with self.assertRaisesRegex(package.QualificationError, "conflicting installed qualification"):
            self.install(self.second)
        self.assertEqual(destination.read_bytes(), b"existing different bytes")
        self.assertEqual(installer.active_digest(self.store), version_one)
        for method in (package.FP3, package.MUSCL):
            self.assertFalse((self.root / package.record_paths(method, self.second_bin)[1]).exists())

    def test_wrong_archive_digest(self):
        path = self.first / "payload.tar.gz"
        data = bytearray(path.read_bytes())
        data[-8] ^= 1
        path.write_bytes(data)
        with self.assertRaisesRegex(package.QualificationError, "archive digest differs"):
            self.install()

    def test_unlisted_and_unsafe_member(self):
        payload = self.work / "payload-first"
        extra = payload / "unlisted"
        extra.write_text("test fixture")
        path = self.first / "payload.tar.gz"
        info = package.read_json(self.first / "manifest.json")
        with tarfile.open(path, "w:gz") as archive:
            archive.add(extra, arcname="../unlisted")
        info["archive"].update(size=path.stat().st_size, sha256=package.sha256(path))
        write_json(self.first / "manifest.json", info)
        sign(self.first, self.key)
        with self.assertRaisesRegex(package.QualificationError, "unexpected archive member"):
            self.install()
        self.assertFalse((self.root / "unlisted").exists())

    def test_swapped_record_rejected_even_if_signed(self):
        payload = self.work / "payload-first"
        first = payload / package.record_paths(package.MUSCL, self.first_bin)[0]
        second = payload / package.record_paths(package.WENO, self.first_bin)[0]
        first.write_bytes(second.read_bytes())
        info = package.read_json(self.first / "manifest.json")
        member = first.relative_to(payload).as_posix()
        info["files"][member].update(size=first.stat().st_size, sha256=package.sha256(first))
        path = self.first / "payload.tar.gz"
        package.write_archive(path, payload, info["files"])
        info["archive"].update(size=path.stat().st_size, sha256=package.sha256(path))
        write_json(self.first / "manifest.json", info)
        sign(self.first, self.key)
        with self.assertRaisesRegex(package.QualificationError, "runtime record metadata mismatch"):
            self.install()

    def test_interruption_preserves_old_or_complete_new_generation(self):
        version_one = self.install()
        original_publish = installer.publish_record
        for after in (False, True):
            for failing_index in range(3):
                steps = 0

                def interrupted(root, relative, data):
                    nonlocal steps
                    current = steps
                    steps += 1
                    if current == failing_index and not after:
                        raise InterruptedError("fixture interruption before record publication")
                    original_publish(root, relative, data)
                    if current == failing_index:
                        raise InterruptedError("fixture interruption after record publication")

                with patch.object(installer, "publish_record", interrupted):
                    with self.assertRaises(InterruptedError):
                        self.install(self.second)
                self.assertEqual(installer.active_digest(self.store), version_one)
                for method in (package.FP3, package.MUSCL, package.WENO):
                    (self.root / package.record_paths(method, self.second_bin)[1]).unlink(missing_ok=True)
        original_switch = installer.activate
        for after in (False, True):
            def interrupted_switch(store, digest):
                if after:
                    original_switch(store, digest)
                raise InterruptedError("fixture generation switch interruption")

            with patch.object(installer, "activate", interrupted_switch):
                with self.assertRaises(InterruptedError):
                    self.install(self.second)
            selected = installer.active_digest(self.store)
            self.assertEqual(selected == version_one, not after)
            self.assertEqual(package.sha256(self.store / "current/bin/fv1d"),
                             self.second_bin if after else self.first_bin)


def check_installed_f6(installation, evidence, full, workers=1):
    from f6_matrix import MATRIX, compare_receipts, read_json

    matrix = read_json(MATRIX)
    selected = {"b1-smooth-muscl-1000", "e1-contact-first-order-100", "e1-moving-shock-trace",
                "reject-swap-two-segments"}
    rows = [row for row in matrix["rows"] if row["kind"] != "development-baseline"
            and (full or row["id"] in selected)]
    evidence.mkdir(parents=True, exist_ok=True)

    def run(row_id):
        bench = Path(__file__).with_name("f6_matrix.py")
        subprocess.run([sys.executable, str(bench), "--row", row_id, "--install", str(installation),
                        "--evidence", str(evidence / row_id)], check=True)

    # Run certificates before the concurrent controls and long-horizon campaigns.
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(run, (row["id"] for row in rows if row["kind"] == "installed")))
    with ThreadPoolExecutor(max_workers=6) as pool:
        list(pool.map(run, (row["id"] for row in rows if row["kind"] != "installed")))
    if full:
        compare_receipts(matrix, evidence)
    return {row["id"]: package.sha256(evidence / row["id"] / "receipt.json") for row in rows}


def native_smoke(bundle, previous=None, f6_full=False, f6_evidence=None, f6_workers=1,
                 euler_baselines=None, euler_evidence=None):
    from fp3_run_native_replay import DT, DX, INITIAL, STEPS, Q, fixture, stage_majorants, word
    from high_order_binary64_native_replay import KEY, REQUEST, case

    with tempfile.TemporaryDirectory(prefix="cfdlean-installed-native-") as directory:
        work = Path(directory)
        copied = work / "test-signed-draft"
        shutil.copytree(bundle, copied)
        key, signer = authority(work)
        sign(copied, key)
        root = work / "root"
        root.mkdir()
        previous_digest = None
        if previous is not None:
            old = work / "previous-test-signed"
            shutil.copytree(previous, old)
            sign(old, key)
            previous_digest = installer.install(old, root, signer)
        digest = installer.install(copied, root, signer)
        installation = root / installer.STORE / "current"
        executable = installation / "bin/fv1d"
        manifest = package.read_json(copied / "manifest.json")
        source = manifest["source"]["commit"]
        records = root / "usr/share/cfdlean"
        envelope = Q(17, 16)
        allowance = stage_majorants(envelope, DX, DT)["local_allowance"]
        fp3 = {"amplitude_word": word(envelope), "timestep_cap_word": word(DT),
               "max_steps": str(STEPS), "error_budget": str(STEPS * len(INITIAL) * DX * allowance)}
        fixtures = [(package.FP3, fixture("ssprk3"), "a-priori", fp3)]
        for method, precision in ((package.MUSCL, 96), (package.WENO, 1024)):
            fixtures.append((method, case(method), KEY, REQUEST | {"precision": precision}))

        def invoke(specification, key, request, mounts):
            with tempfile.TemporaryDirectory(dir=work, prefix="case-") as directory:
                current = Path(directory)
                write_json(current / "case.json", specification)
                write_json(current / "request.json", {"schema_version": 1, "methods": {key: request}})
                subprocess.run([
                    "bwrap", "--die-with-parent", "--ro-bind", "/", "/", "--proc", "/proc", "--dev", "/dev",
                    "--tmpfs", "/usr/share", "--dir", "/usr/share/cfdlean", "--ro-bind", mounts,
                    "/usr/share/cfdlean", "--bind", current, current, "--chdir", current,
                    "--setenv", "CFDLEAN_REVISION", source, executable, "--case", "case.json",
                    "--output", "output", "--guarantees", "request.json",
                ], check=True, capture_output=True, timeout=240)
                data = package.read_json(current / "output/run.json")["guarantees"]
                package.require(data["executable_sha256"] == package.sha256(executable), "wrong installed solver")
                return data["results"][key]

        binary = package.sha256(executable)
        swapped = work / "swapped"
        shutil.copytree(records, swapped)
        fp3_path, muscl, weno = [Path(package.record_paths(name, binary)[1]).relative_to("usr/share/cfdlean")
                                 for name in (package.FP3, package.MUSCL, package.WENO)]
        ml, we = (swapped / muscl).read_bytes(), (swapped / weno).read_bytes()
        for relative, payload in ((fp3_path, ml), (muscl, we), (weno, ml)):
            (swapped / relative).write_bytes(payload)
        results = {}
        for name, spec, key, request in fixtures:
            accepted = invoke(spec, key, request, records)
            refused = invoke(spec, key, request, swapped)
            assert accepted["status"] == "accepted", accepted
            assert refused["status"] == "unavailable" and refused["reason"] == "native-qualification-unavailable", refused
            results[name] = {"installed": accepted["status"], "swapped": refused["reason"]}
        f6 = None
        if package.includes_f6(manifest["source"]):
            f6 = check_installed_f6(installation.resolve(), f6_evidence or work / "f6-acceptance",
                                    f6_full, f6_workers)
        euler = None
        if package.includes_euler_matrices(manifest["source"]):
            from euler_qualified_matrix import FAMILIES, run_matrix
            package.require(euler_baselines is not None, "installed Euler checks require both historical baselines")
            baselines = {family: (euler_baselines / family).resolve() for family in FAMILIES}
            euler = run_matrix(installation.resolve(), euler_evidence or work / "euler-acceptance",
                               workers=f6_workers, baselines=baselines)
        assert len(installer.withdraw(root, binary)) == 3
        for name, spec, key, request in fixtures:
            refused = invoke(spec, key, request, records)
            assert refused["status"] == "unavailable" and refused["reason"] == "native-qualification-unavailable", refused
            results[name]["withdrawn"] = refused["reason"]
        receipt = {"generation": digest, "methods": results, "scope": "isolated test authority"}
        if f6 is not None:
            receipt["f6_receipts"] = f6
        if euler is not None:
            receipt["euler_receipts"] = euler
        if previous_digest is not None:
            assert installer.rollback(root, previous_digest, signer) == previous_digest
            assert installer.active_digest(root / installer.STORE) == previous_digest
            receipt["upgrade_from"] = previous_digest
            receipt["rollback"] = previous_digest
        print(json.dumps(receipt, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native-bundle", type=Path)
    parser.add_argument("--previous-native-bundle", type=Path)
    parser.add_argument("--f6-full", action="store_true", help="repeat the entire matrix on the installed package")
    parser.add_argument("--f6-evidence", type=Path)
    parser.add_argument("--f6-workers", type=int, choices=(1, 2), default=1)
    parser.add_argument("--euler-baselines", type=Path, help="directory containing the f7 and f8 historical binaries")
    parser.add_argument("--euler-evidence", type=Path, help="destination for the isolated installed Euler receipts")
    arguments = parser.parse_args()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(PolicyTests)
    if not unittest.TextTestRunner(verbosity=2).run(suite).wasSuccessful():
        sys.exit(1)
    if arguments.native_bundle:
        native_smoke(arguments.native_bundle, arguments.previous_native_bundle,
                     arguments.f6_full, arguments.f6_evidence, arguments.f6_workers,
                     arguments.euler_baselines, arguments.euler_evidence)
