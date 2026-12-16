"""Capture the installed F6 certificates on the actual release executables."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from f6_matrix import MATRIX, ROOT, SHARE, SOURCE_FIXTURES, read_json, validate_matrix


def capture(payload, workers=1):
    matrix = read_json(MATRIX)
    validate_matrix(matrix)
    share = payload / SHARE
    share.mkdir(parents=True)
    guides = share / "guides"
    guides.mkdir()
    shutil.copyfile(MATRIX, share / "acceptance-matrix.json")
    for case in {Path(row["case"]).name for row in matrix["rows"] if row.get("case")}:
        shutil.copyfile(SOURCE_FIXTURES / case, share / case)
    for name in ("f6-segmented-replay.md", "f6-moving-shock.md", "upgrade-v0.5.md"):
        text = (ROOT / "docs/guides" / name).read_text()
        (guides / name).write_text(text.replace("../../specifications/CONTRACTS-FV-LONG-HORIZON-matrix.json",
                                                "../acceptance-matrix.json"))

    rows = [row["id"] for row in matrix["rows"] if row["kind"] == "installed"]
    replay = payload / "replay/f6"
    replay.mkdir()
    with tempfile.TemporaryDirectory(prefix="f6-qualification-", dir=payload.parent) as work:
        evidence = Path(work)

        def run(row_id):
            print(f"Capturing F6 certificate {row_id}", file=sys.stderr, flush=True)
            subprocess.run([sys.executable, str(Path(__file__).with_name("f6_matrix.py")), "--row", row_id,
                            "--install", str(payload), "--evidence", str(evidence / row_id)], check=True)
            shutil.copyfile(evidence / row_id / "receipt.json", replay / f"{row_id}.json")
            print(f"Captured F6 certificate {row_id}", file=sys.stderr, flush=True)
        # Report in frozen matrix order even when independent rows finish out of order.
        with ThreadPoolExecutor(max_workers=workers) as pool:
            list(pool.map(run, rows))
        for row_id in rows:
            print(row_id, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("payload", type=lambda path: Path(path).resolve())
    parser.add_argument("--workers", type=int, choices=(1, 2), default=1)
    args = parser.parse_args()
    capture(args.payload, args.workers)
