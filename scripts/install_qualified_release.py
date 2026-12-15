"""Verify, install, roll back or withdraw an authenticated CFD_Lean bundle."""

import argparse
from contextlib import contextmanager
from datetime import datetime, timezone
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile

from qualified_release import (
    BINARIES, FP3, HO64_THEOREMS, RELEASE_REVIEWS, TARGET, QualificationError,
    canonical_json, decode_json, inventory, is_hex, method_bindings, record_paths,
    required_context_files, require, safe_member, sha256, source_metadata, utc_time, validate_source,
)


NAMESPACE = "cfdlean-qualified-release-v1"
STORE = "usr/local/lib/cfdlean/qualified"
MANIFEST_LIMIT = 4 * 1024 * 1024
SIGNATURE_LIMIT = 65536


def fsync_directory(path):
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def directories(root, relative, create=False):
    for part in Path(relative).parts:
        root = root / part
        try:
            mode = root.lstat().st_mode
        except FileNotFoundError:
            if not create:
                continue
            try:
                root.mkdir()
            except FileExistsError:
                # A concurrent installer may have created the directory first.
                pass
            else:
                root.chmod(0o755)
                fsync_directory(root.parent)
            mode = root.lstat().st_mode
        require(stat.S_ISDIR(mode), f"installation path is not a real directory: {root}")
    return root


def regular_file(path, maximum=None):
    info = path.lstat()
    require(stat.S_ISREG(info.st_mode), f"not a regular file: {path}")
    if maximum is not None:
        require(info.st_size <= maximum, f"oversized file: {path}")
    return info


def bounded_bytes(path, maximum):
    regular_file(path, maximum)
    with path.open("rb") as stream:
        data = stream.read(maximum + 1)
    require(len(data) <= maximum, f"oversized file: {path}")
    return data


def attest(manifest_path, signature_path, signers, principal, revocations=None):
    data = bounded_bytes(manifest_path, MANIFEST_LIMIT)
    signature = bounded_bytes(signature_path, SIGNATURE_LIMIT)
    require(re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9@._+-]*", principal), "invalid signature principal")
    require(signers.is_file(), "missing external allowed-signers file")
    command = ["ssh-keygen", "-Y", "verify", "-f", str(signers.absolute()), "-I", principal, "-n", NAMESPACE]
    if revocations is not None:
        require(revocations.is_file(), "missing external revocation list")
        command += ["-r", str(revocations.absolute())]
    with tempfile.TemporaryDirectory(prefix="cfdlean-signature-") as directory:
        trusted_input = Path(directory) / "manifest.sig"
        trusted_input.write_bytes(signature)
        result = subprocess.run([*command, "-s", str(trusted_input)], input=data, capture_output=True)
    require(result.returncode == 0, "manifest signature is not authorized")
    manifest = decode_json(data)
    validate_manifest(manifest, data)
    return manifest, data, signature


def validate_manifest(manifest, data):
    require(isinstance(manifest, dict) and set(manifest) == {
        "schema_version", "source", "target", "valid_from", "expires", "publication", "archive",
        "files", "methods", "scientific_reviews",
    } and type(manifest["schema_version"]) is int and manifest["schema_version"] == 1
        and manifest["target"] == TARGET and data == canonical_json(manifest), "invalid signed manifest schema")
    source = validate_source(manifest["source"])
    require(manifest["publication"] == ("private distribution" if source["stage"] == "tagged"
                                       else "not for distribution"), "invalid distribution label")
    check_validity(manifest)
    archive = manifest["archive"]
    require(isinstance(archive, dict) and set(archive) == {"name", "size", "sha256"}
            and archive["name"] == "payload.tar.gz" and type(archive["size"]) is int and archive["size"] > 0
            and is_hex(archive["sha256"], 64), "invalid signed archive identity")
    files = manifest["files"]
    require(isinstance(files, dict) and BINARIES | required_context_files(source["stage"]) <= files.keys(),
            "signed manifest omits required package members")
    for name, info in files.items():
        require(safe_member(name) and isinstance(info, dict) and set(info) == {"sha256", "size", "mode"}
                and type(info["size"]) is int and info["size"] >= 0 and is_hex(info["sha256"], 64)
                and info["mode"] == (0o755 if name in BINARIES else 0o644), f"invalid signed member {name}")
    expected_reviews = {key: {"commit": commit, "verdict_sha256": verdict}
                        for key, (commit, verdict) in RELEASE_REVIEWS.items()}
    require(manifest["scientific_reviews"] == expected_reviews, "scientific acceptance references differ")


def check_validity(manifest):
    now = datetime.now(timezone.utc)
    require(utc_time(manifest["valid_from"]) <= now < utc_time(manifest["expires"]),
            "signed manifest is outside its validity interval")


def copy_verified_archive(package, temporary, manifest):
    expected = manifest["archive"]
    original = package / expected["name"]
    require(regular_file(original).st_size == expected["size"], "package archive size differs")
    staged = temporary / "archive.tar.gz"
    with original.open("rb") as source, staged.open("xb") as target:
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            require(target.tell() + len(chunk) <= expected["size"], "package archive grew during staging")
            target.write(chunk)
    require(staged.stat().st_size == expected["size"] and sha256(staged) == expected["sha256"],
            "package archive digest differs")
    return staged


def unpack(archive, payload, files):
    payload.mkdir()
    payload.chmod(0o755)
    seen = set()
    with tarfile.open(archive, "r:gz") as members:
        for item in members:
            name = item.name
            require(name in files and name not in seen and item.isfile()
                    and item.size == files[name]["size"], f"unexpected archive member {name}")
            seen.add(name)
            destination = payload / name
            directories(payload, Path(name).parent, create=True)
            with destination.open("xb") as target, members.extractfile(item) as source:
                shutil.copyfileobj(source, target)
                os.fchmod(target.fileno(), files[name]["mode"])
                target.flush()
                os.fsync(target.fileno())
            require(sha256(destination) == files[name]["sha256"], f"archive member digest differs: {name}")
    require(seen == files.keys(), "archive is missing signed files")


def verify_payload(payload, manifest):
    require(stat.S_ISDIR(payload.lstat().st_mode), "payload must be a real directory")
    files = inventory(payload)
    require(files == manifest["files"], "payload membership or byte digest differs")
    for name, info in files.items():
        require(stat.S_IMODE((payload / name).lstat().st_mode) == info["mode"],
                f"installed file mode differs: {name}")
    source = source_metadata(payload)
    require(source == manifest["source"], "signed and captured source identities differ")
    methods = method_bindings(payload, files, source)
    require(methods == manifest["methods"], "signed and captured method bindings differ")
    records = {value["qualification"]["path"] for value in methods.values() if "qualification" in value}
    require(records == {name for name in files if name.startswith("records/")}, "unexpected payload qualification")


def approved_records(payload, manifest):
    for method in (FP3, *HO64_THEOREMS):
        item = manifest["methods"][method]["qualification"]
        yield Path(item["install_path"]), bounded_bytes(payload / item["path"], SIGNATURE_LIMIT)


def preflight_records(root, records, *, require_installed=False):
    for relative, data in records:
        parent = directories(root, relative.parent)
        destination = parent / relative.name
        try:
            existing = bounded_bytes(destination, SIGNATURE_LIMIT)
        except FileNotFoundError:
            require(not require_installed, f"runtime qualification withdrawn or missing: {relative}")
            continue
        require(existing == data, f"conflicting installed qualification: {relative}")


def publish_record(root, relative, data):
    parent = directories(root, relative.parent, create=True)
    destination = parent / relative.name
    try:
        existing = bounded_bytes(destination, SIGNATURE_LIMIT)
    except FileNotFoundError:
        pass
    else:
        require(existing == data, f"conflicting installed qualification: {relative}")
        return
    with tempfile.NamedTemporaryFile(prefix=".qualification-", dir=parent, delete=False) as stream:
        staged = Path(stream.name)
        try:
            stream.write(data)
            os.fchmod(stream.fileno(), 0o644)
            stream.flush()
            os.fsync(stream.fileno())
            # Retain an immutable existing record even if another tool ignored the installer lock.
            try:
                os.link(staged, destination)
            except FileExistsError:
                require(bounded_bytes(destination, SIGNATURE_LIMIT) == data,
                        f"conflicting installed qualification: {relative}")
            fsync_directory(parent)
        finally:
            staged.unlink(missing_ok=True)


@contextmanager
def installation_lock(root):
    require(root.is_dir(), "installation root must be an existing directory")
    store = directories(root, STORE, create=True)
    fd = os.open(store / ".lock", os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
    with os.fdopen(fd, "wb") as stream:
        require(stat.S_ISREG(os.fstat(stream.fileno()).st_mode), "invalid installation lock")
        fcntl.flock(stream, fcntl.LOCK_EX)
        yield store


def activate(store, digest):
    active = store / "current"
    with tempfile.TemporaryDirectory(prefix=".switch-", dir=store) as temporary:
        staged = Path(temporary) / "current"
        staged.symlink_to(f"generations/{digest}/payload")
        os.replace(staged, active)
        fsync_directory(store)


def active_digest(store):
    path = store / "current"
    try:
        target = os.readlink(path)
    except FileNotFoundError:
        return None
    match = re.fullmatch(r"generations/([a-f0-9]{64})/payload", target)
    require(match is not None, "unexpected active generation link")
    return match[1]


def generation_path(store, digest):
    require(is_hex(digest, 64), "invalid manifest digest")
    return directories(store, Path("generations") / digest)


def check_update(store, manifest):
    current = active_digest(store)
    if current is None:
        return
    prior_path = generation_path(store, current) / "manifest.json"
    saved = bounded_bytes(prior_path, MANIFEST_LIMIT)
    require(hashlib.sha256(saved).hexdigest() == current, "active generation manifest was modified")
    old = decode_json(saved)["source"]
    new = manifest["source"]
    if old["stage"] == "tagged":
        require(new["stage"] == "tagged", "cannot replace a tagged installation with a draft")
    version = lambda source: tuple(int(part) for part in source["version"][1:].split("."))
    require(version(new) >= version(old), "downgrade requires explicit rollback")
    if version(new) == version(old):
        require(new == old, "release version already belongs to a different source identity")


def install(package, root, signer_options):
    manifest, data, signature = attest(package / "manifest.json", package / "manifest.sig", *signer_options)
    require(root != Path("/") or manifest["source"]["stage"] == "tagged", "draft package refused on production root")
    with installation_lock(root) as store:
        check_validity(manifest)
        check_update(store, manifest)
        with tempfile.TemporaryDirectory(prefix=".package-", dir=store) as temporary:
            temporary = Path(temporary)
            staged = temporary / "generation"
            staged.mkdir()
            staged.chmod(0o755)
            verified_archive = copy_verified_archive(package, temporary, manifest)
            payload = staged / "payload"
            unpack(verified_archive, payload, manifest["files"])
            verify_payload(payload, manifest)
            records = list(approved_records(payload, manifest))
            preflight_records(root, records)
            for name, contents in (("manifest.json", data), ("manifest.sig", signature)):
                with (staged / name).open("wb") as stream:
                    stream.write(contents)
                    stream.flush()
                    os.fsync(stream.fileno())
            for directory, _, _ in os.walk(staged, topdown=False):
                fsync_directory(directory)
            check_validity(manifest)
            digest = sha256(staged / "manifest.json")
            destination = generation_path(store, digest)
            if destination.exists():
                require(bounded_bytes(destination / "manifest.json", MANIFEST_LIMIT) == data,
                        "existing generation manifest differs")
                verify_payload(destination / "payload", manifest)
                # The supplied signature may renew trust for the identical manifest after a key rotation.
                os.replace(staged / "manifest.sig", destination / "manifest.sig")
                fsync_directory(destination)
            else:
                generations = directories(store, "generations", create=True)
                os.rename(staged, destination)
                fsync_directory(generations)
            for relative, record in records:
                publish_record(root, relative, record)
            check_validity(manifest)
            activate(store, digest)
        return digest


def rollback(root, digest, signer_options):
    with installation_lock(root) as store:
        destination = generation_path(store, digest)
        manifest, data, _ = attest(destination / "manifest.json", destination / "manifest.sig", *signer_options)
        require(hashlib.sha256(data).hexdigest() == digest, "retained manifest digest differs")
        require(root != Path("/") or manifest["source"]["stage"] == "tagged", "draft rollback refused")
        verify_payload(destination / "payload", manifest)
        # Withdrawal and incomplete installs stay effective through rollback.
        preflight_records(root, list(approved_records(destination / "payload", manifest)), require_installed=True)
        check_validity(manifest)
        activate(store, digest)
    return digest


def withdraw(root, executable_digest):
    removed = []
    with installation_lock(root):
        targets = []
        for method in (FP3, *HO64_THEOREMS):
            relative = Path(record_paths(method, executable_digest)[1])
            target = directories(root, relative.parent) / relative.name
            try:
                regular_file(target, SIGNATURE_LIMIT)
            except FileNotFoundError:
                continue
            targets.append(target)
        for target in targets:
            target.unlink()
            fsync_directory(target.parent)
            removed.append(str(target.relative_to(root)))
    return removed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    install_parser = sub.add_parser("install")
    install_parser.add_argument("package", type=Path)
    rollback_parser = sub.add_parser("rollback")
    rollback_parser.add_argument("manifest_sha256")
    withdrawal = sub.add_parser("withdraw")
    withdrawal.add_argument("executable_sha256")
    for command in (install_parser, rollback_parser, withdrawal):
        command.add_argument("--root", type=Path, default=Path("/"))
    for command in (install_parser, rollback_parser):
        command.add_argument("--allowed-signers", type=Path, required=True)
        command.add_argument("--principal", required=True)
        command.add_argument("--revocations", type=Path)
    args = parser.parse_args()
    root = args.root.resolve()
    try:
        if args.command == "withdraw":
            result = {"removed": withdraw(root, args.executable_sha256)}
        else:
            signer = args.allowed_signers, args.principal, args.revocations
            if args.command == "install":
                digest = install(args.package, root, signer)
            else:
                digest = rollback(root, args.manifest_sha256, signer)
            result = {"active_manifest_sha256": digest, "executable_directory": str(root / STORE / "current/bin")}
    except (OSError, ValueError, tarfile.TarError, KeyError, TypeError) as error:
        print(f"qualification {args.command} refused: {error}", file=sys.stderr)
        return 1
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
