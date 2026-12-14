#!/usr/bin/env python3
"""FP-1 manifest pins: every git package of fp/lake-manifest.json is checked out at its pinned revision in
fp/.lake/packages, FloatLib is pinned by its full SHA, and a package in both manifests has the same revision
(one Mathlib pin for the project). The root manifest is not changed by FP-1."""
import hashlib
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
FLOATLIB = "7835e85cafd3cc9af7ebfe194fa36c51f5e7a97c"


def git_packages(path):
    return {p["name"]: p for p in json.loads(path.read_text())["packages"] if p["type"] == "git"}


def check_staged_sources():
    staged = ROOT / "fp/.lake/cfdlean-src"
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    tracked = subprocess.check_output(
        ["git", "ls-tree", "-r", "--name-only", "-z", revision], cwd=ROOT
    ).decode().split("\0")

    def build_source(name):
        return name.endswith((".lean", ".c")) or pathlib.Path(name).name in {
            "lean-toolchain", "lakefile.toml", "lake-manifest.json"
        }

    expected = {name for name in tracked if build_source(name)}
    observed = {path.relative_to(staged).as_posix() for path in staged.rglob("*")
                if path.is_file() and build_source(path.name)}
    if observed != expected:
        sys.exit(f"Staged build source set differs from {revision}. "
                 f"Missing: {sorted(expected - observed)}. Extra: {sorted(observed - expected)}.")
    print("Staged source commit", revision)
    for name in sorted(expected):
        data = (staged / name).read_bytes()
        committed = subprocess.check_output(["git", "show", f"{revision}:{name}"], cwd=ROOT)
        if data != committed:
            sys.exit(f"Staged source differs from {revision}: {name}")
        print(hashlib.sha256(data).hexdigest(), name)


def main():
    check_staged_sources()
    fp = git_packages(ROOT / "fp" / "lake-manifest.json")
    root = git_packages(ROOT / "lake-manifest.json")
    errors = []
    floatlib = fp.get("floatlib", {})
    if floatlib.get("rev") != FLOATLIB or floatlib.get("inputRev") != FLOATLIB:
        errors.append(f"floatlib is not pinned to {FLOATLIB}")
    if not re.search(rf'rev = "{FLOATLIB}"', (ROOT / "fp" / "lakefile.toml").read_text()):
        errors.append("fp/lakefile.toml does not pin floatlib by its full SHA")
    for name in sorted(set(fp) & set(root)):
        if fp[name]["rev"] != root[name]["rev"]:
            errors.append(f"{name}: fp pin {fp[name]['rev']} differs from the root pin {root[name]['rev']}")
    for name, package in sorted(fp.items()):
        checkout = ROOT / "fp" / ".lake" / "packages" / name
        head = subprocess.run(["git", "-C", str(checkout), "rev-parse", "HEAD"], capture_output=True, text=True)
        if head.returncode != 0 or head.stdout.strip() != package["rev"]:
            errors.append(f"{name}: checkout {head.stdout.strip() or 'missing'} differs from pin {package['rev']}")
    if errors:
        sys.exit("\n".join(errors))
    print(f"fp manifest: {len(fp)} git packages at their pins; {len(set(fp) & set(root))} shared with the root")


if __name__ == "__main__":
    main()
