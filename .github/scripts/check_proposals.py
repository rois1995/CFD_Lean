"""Check declared block coverage and milestone principle references."""

import json
import os
from pathlib import Path
import re
import sys

from check_docs import git, markdown_lines


def coverage(lines):
    heading = "## Block coverage"
    if lines.count(heading) != 1:
        yield "expected one Block coverage section"
        return
    records = []
    for line in lines[lines.index(heading) + 1:]:
        if re.match(r"^#{1,2} ", line):
            break
        if line.startswith("- "):
            records.append(line)
    if len(records) == 1 and re.fullmatch(r"- No block impact: (?!<)\S.*", records[0]):
        return
    sources = [line for line in records if re.fullmatch(r"- Inventory: (?!BASE_SHA)\S.*", line)]
    cases = [line.removeprefix("- Cases: ") for line in records if line.startswith("- Cases: ")]
    if len(sources) != 1 or len(cases) != 1:
        yield "provide Inventory and Cases or justify No block impact"
        return
    ids = [name.strip() for name in cases[0].split(",")]
    if len(ids) != len(set(ids)) or not all(re.fullmatch(r"[a-zA-Z0-9._-]+", name) for name in ids):
        yield "invalid or duplicate case ID"
        return
    missing = set(ids)
    for line in records:
        if line in sources or line.startswith("- Cases: "):
            continue
        row = re.fullmatch(r"- (?:Cover|Exclude): ([^ ]+) \| ([^|]+)\| ([^|]+)", line)
        if not row or not all(field.strip() for field in row.groups()):
            yield f"expected case ID, path or exclusion reason, and checks: {line}"
        elif row[1] not in missing:
            yield f"duplicate or undeclared case: {row[1]}"
        else:
            missing.remove(row[1])
    if missing:
        yield "missing coverage for " + ", ".join(sorted(missing))


def issues(path):
    if re.search(r"-(?:proposal|amendment(?:-\d+)?)\.md$", path.name, re.I):
        lines = [line.strip() for line in markdown_lines(path) if not line.startswith(("    ", "\t"))]
        if path.name.lower().endswith("-proposal.md") and not any(
                re.fullmatch(r"#{1,6}\s+Principles compliance(?:\s+#+)?", line) for line in lines):
            yield f"{path}: missing Principles compliance heading"
        for error in coverage(lines):
            yield f"{path}: {error}"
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
    changes = git("diff", "--name-status", "--no-renames", "--diff-filter=AM", "-z",
                base, head, "--", "specifications/")
    entries = iter(changes.split(b"\0")[:-1])
    errors = []
    for status in entries:
        name = next(entries)
        path = Path(os.fsdecode(name))
        if status == b"A" or path.suffix.lower() == ".md":
            errors.extend(issues(path))
    if errors:
        sys.exit("\n".join(errors))


if __name__ == "__main__":
    main(*sys.argv[1:])
