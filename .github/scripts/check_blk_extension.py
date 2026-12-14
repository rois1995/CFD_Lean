#!/usr/bin/env python3
"""Verify that the BLK HLL extension is additive against its develop base."""

import re
import subprocess
import sys


EXTENSION = "CFDLean/Exec/FV/Contracts/Blocks/Extension/"
UMBRELLA = "CFDLean/Exec/FV/Contracts/Blocks.lean"
VERIFIER = "scripts/verify.py"
ALLOWED = {
    UMBRELLA,
    VERIFIER,
    "specifications/CONTRACTS-BLK-results.json",
    "references/CONTRACTS-BLK.md",
    "catalog/theorems.json",
    "catalog/README.md",
    "docs/ARCHITECTURE-GRAPH.md",
    "docs/generated/graphs/imports.dot",
    "docs/generated/graphs/imports.graphml",
    "docs/generated/graphs/imports.json",
    "docs/generated/imports.json",
    "evidence/SHA256SUMS",
    "evidence/binding-type-diff.json",
    "evidence/bindings-diff.patch",
    "evidence/build.log",
    "evidence/inherited-types.json",
    "evidence/kernel-inventory.log",
    "evidence/raw-types.json",
    "evidence/verification.json",
}
EXTENSION_IMPORT = re.compile(rb"^import CFDLean\.Exec\.FV\.Contracts\.Blocks\.Extension\.[\w.]+\n", re.M)
RAW_PIN = re.compile(rb'^RAW_TYPES_SHA256 = "[a-f0-9]{64}"$', re.M)


def git(*args):
    return subprocess.check_output(["git", *args])


def check(base, head):
    paths = git("diff", "--no-renames", "--name-only", "-z", base, head, "--").decode().split("\0")
    if not any(path.startswith(EXTENSION) for path in paths):
        return []
    errors = [path for path in paths if path and path not in ALLOWED and not path.startswith(EXTENSION)]
    if UMBRELLA in paths:
        old = git("show", f"{base}:{UMBRELLA}")
        new = git("show", f"{head}:{UMBRELLA}")
        if EXTENSION_IMPORT.sub(b"", new) != old:
            errors.append(f"{UMBRELLA} changes existing imports or other content")
    if VERIFIER in paths:
        old, old_count = RAW_PIN.subn(b"", git("show", f"{base}:{VERIFIER}"))
        new, new_count = RAW_PIN.subn(b"", git("show", f"{head}:{VERIFIER}"))
        if old_count != 1 or new_count != 1 or new != old:
            errors.append(f"{VERIFIER} changes content outside the raw-types evidence pin")
    return errors


def main():
    base, head = sys.argv[1:]
    errors = check(base, head)
    if errors:
        sys.exit("BLK extension changes protected paths or content:\n" + "\n".join(errors))


if __name__ == "__main__":
    main()
