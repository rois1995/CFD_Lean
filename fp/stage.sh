#!/usr/bin/env bash
# Stage the repository's tracked tree at HEAD into fp/.lake/cfdlean-src (FP-1 packaging).
# The `lake comparator` sandbox binds back only the project directory, so `cfdlean` cannot be `path = ".."`.
set -euo pipefail
fp_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(git -C "$fp_dir" rev-parse --show-toplevel)"
dest="$fp_dir/.lake/cfdlean-src"
rm -rf "$dest"
mkdir -p "$dest"
git -C "$root" archive HEAD | tar -x -C "$dest"
echo "staged $(git -C "$root" rev-parse HEAD) into $dest"
