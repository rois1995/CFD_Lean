"""Verify the exact archived and active Euler closures for the 2D profile retirement."""

import hashlib
import json
from pathlib import Path
import sys


INTERVAL_SCALAR_ARCHIVE = "specifications/CONTRACTS-C3-e1ib-archive-bindings.json"
OLD_SCALAR_MODULE = b"CFDLean.Exec.E1.IntervalKernel"
NEW_SCALAR_MODULE = b"CFDLean.Exec.E1.IntervalScalar"
MOVED_SCALAR_ROWS = {
    f"_private.{NEW_SCALAR_MODULE.decode()}.0.CFDLean.Exec.E1.Interval.{name}"
    for name in ("unary", "binary", "constant")
} | {"CFDLean.Exec.E1.Interval.instScalarEval"}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def read_closure(path, expected_hash, expected_count, *, scalar_move=False):
    data = Path(path).read_bytes()
    if sha256(data) != expected_hash:
        raise ValueError(f"Euler executable closure differs from its fixed hash: {path}")
    rows = {}
    for line in data.splitlines(keepends=True):
        if not line.startswith(b"C3_EXPR "):
            raise ValueError(f"Malformed Euler closure evidence: {path}")
        name = json.loads(line[len(b"C3_EXPR "):])["name"]
        # Only the three private helpers and their instance carry the moved module name.
        if scalar_move and name in MOVED_SCALAR_ROWS:
            name = name.replace(NEW_SCALAR_MODULE.decode(), OLD_SCALAR_MODULE.decode())
            line = line.replace(NEW_SCALAR_MODULE, OLD_SCALAR_MODULE)
        if name in rows:
            raise ValueError(f"Repeated declaration in Euler closure evidence: {name}")
        rows[name] = sha256(line)
    if len(rows) != expected_count:
        raise ValueError(f"Unexpected number of Euler closure declarations: {path}")
    return rows


def verify(archive_path, live_path, bindings, scalar_move_sha256=None):
    archive = read_closure(archive_path, bindings["historical_sha256"], bindings["archive_constant_count"])
    live = read_closure(live_path, scalar_move_sha256 or bindings["candidate_sha256"],
                        bindings["candidate_constant_count"], scalar_move=scalar_move_sha256 is not None)
    delta = {name: {"archive": archive.get(name), "candidate": live.get(name)}
             for name in archive.keys() | live.keys() if archive.get(name) != live.get(name)}
    if delta != bindings["changes"]:
        raise ValueError("The Euler executable closure changes exceed the pinned profile retirement")
    print(f"Verified {len(archive)} archived and {len(live)} active Euler declarations")


if __name__ == "__main__":
    scope = Path(__file__).resolve().parents[1] / INTERVAL_SCALAR_ARCHIVE
    scalar_move = json.loads(scope.read_bytes())["euler_scalar_move"]["candidate_sha256"] if scope.is_file() else None
    verify(sys.argv[1], sys.argv[2], json.loads(Path(sys.argv[3]).read_bytes()), scalar_move)
