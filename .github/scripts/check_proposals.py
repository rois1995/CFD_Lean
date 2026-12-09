"""Check the Principles references in newly added milestone contracts."""

import json
import os
from pathlib import Path
import re
import sys

from check_docs import git, markdown_lines


def issues(path):
    if path.name.endswith("-proposal.md"):
        if not any(re.fullmatch(r" {0,3}#{1,6}\s+Principles compliance(?:\s+#+)?\s*", line)
                   for line in markdown_lines(path)):
            yield f"{path}: missing Principles compliance heading"
    elif path.name.endswith("-results.json"):
        try:
            rows = json.loads(path.read_text(encoding="utf-8"))["results"]
        except (ValueError, KeyError, TypeError) as error:
            yield f"{path}: invalid result map ({error})"
            return
        if not isinstance(rows, list) or not rows:
            yield f"{path}: results must be a non-empty list"
            return
        for index, row in enumerate(rows):
            principles = row.get("principles") if isinstance(row, dict) else None
            if not isinstance(principles, list) or not principles:
                yield f"{path}: results[{index}] requires a non-empty principles list"


def main(base, head):
    added = git("diff", "--name-only", "--no-renames", "--diff-filter=A", "-z",
                base, head, "--", "specifications/")
    errors = [error for name in added.split(b"\0") if name
              for error in issues(Path(os.fsdecode(name)))]
    if errors:
        sys.exit("\n".join(errors))


if __name__ == "__main__":
    main(*sys.argv[1:])
