"""Check declared block coverage, CI budgets and milestone principle references."""

import hashlib
import json
import os
from pathlib import Path
import re
import sys

from check_docs import git, markdown_content_lines


BLOCK_COVERAGE = "## Block coverage"
CI_BUDGET = "## CI budget"


def is_proposal(path):
    return re.search(r"-(?:proposal|amendment(?:-\d+)?)\.md$", path.name, re.I) is not None


def proposal_lines(text):
    return [line.strip() for line in markdown_content_lines(text) if not line.startswith(("    ", "\t"))]


def section_records(lines, heading):
    records = []
    for line in lines[lines.index(heading) + 1:]:
        if re.match(r"^#{1,2} ", line):
            break
        if line.startswith("- "):
            records.append(line)
    return records


def no_block_impact(records):
    return len(records) == 1 and re.fullmatch(r"- No block impact: (?!<)\S.*", records[0])


def historical_budget(path):
    if path.parent != Path("specifications") or not path.name.startswith("CONTRACTS-FV-EULER-HO-"):
        return False
    frozen = Path("specifications/Modular-CI-proposal.md").read_bytes()
    if hashlib.sha256(frozen).hexdigest() != "824cbaa0fe0e60b00a7589629b7756b7407e17a5a2b347443be6dfd1ce34de99":
        return False
    return f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {path}" in frozen.decode().splitlines()


def bindings(records, blocks):
    expected = {line.split()[2] for line in blocks if line.startswith(("- Cover: ", "- Exclude: "))
                and len(line.split()) >= 3}
    for line in records:
        fields = [v.strip() for v in line.removeprefix("- Bind: ").split("|")]
        if len(fields) != 12 or fields[0] not in expected or not all(fields):
            yield f"invalid, duplicate or unlisted CI binding: {line}"
            continue
        case, level, theorem, domain, premises, route, binary, rounding, result, negative, stage, deps = fields
        expected.remove(case)
        if level not in ("experiment", "checked", "conditional", "certified") or stage not in (
                "Push", "Component", "Candidate", "Release"):
            yield f"{case}: unknown evidence level or stage"
        if premises != "closed" and not premises.startswith("open "):
            yield f"{case}: declare closed or open premises"
        if level == "certified" and (premises != "closed" or not all(
                re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)+", name) for name in theorem.split(","))
                or any(v.lower() in ("none", "unknown", "gap", "pending") for v in fields[2:])):
            yield f"{case}: incomplete certification chain"
    if expected:
        yield "missing CI bindings for " + ", ".join(sorted(expected))


def ci_budget(lines, blocks):
    if lines.count(CI_BUDGET) != 1:
        yield "expected one CI budget section"
        return
    records = section_records(lines, CI_BUDGET)
    if (no_block_impact(blocks) and len(records) == 1
            and re.fullmatch(r"- Unchanged CI: (?!<)\S.*", records[0])):
        return
    claims = [line for line in records if line.startswith("- Bind: ")]
    yield from bindings(claims, blocks)
    records = [line for line in records if line not in claims]
    for field in ("Baseline", "Evidence", "Preflight"):
        if sum(bool(re.fullmatch(rf"- {field}: (?!<)\S.*", line)) for line in records) != 1:
            yield f"expected one CI {field} record"
    for stage in ("Push", "Component", "Candidate", "Release"):
        pattern = rf"- {stage}: jobs=([0-9]+) runs=([0-9]+) runner-min=([0-9]+)"
        limits = [m.groups() for line in records if (m := re.fullmatch(pattern, line))]
        if len(limits) != 1:
            yield f"expected one CI limit for {stage}"
            continue
        jobs, runs, minutes = (bool(value.strip("0")) for value in limits[0])
        if jobs != minutes or (not jobs and (runs or stage == "Candidate")):
            yield f"inconsistent CI limits for {stage}"
    if len(records) != 7:
        yield "expected three CI planning records and four limits"


def coverage(records):
    if no_block_impact(records):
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


def issues(path, predecessor=None):
    if is_proposal(path):
        lines = proposal_lines(path.read_text(encoding="utf-8"))
        # Historical records can receive editorial maintenance without retroactive coverage.
        old = proposal_lines(predecessor) if predecessor is not None else []
        if predecessor is not None and not {BLOCK_COVERAGE, CI_BUDGET}.intersection(lines + old):
            return
        if path.name.lower().endswith("-proposal.md") and not any(
                re.fullmatch(r"#{1,6}\s+Principles compliance(?:\s+#+)?", line) for line in lines):
            yield f"{path}: missing Principles compliance heading"
        if lines.count(BLOCK_COVERAGE) != 1:
            yield f"{path}: expected one Block coverage section"
            return
        blocks = section_records(lines, BLOCK_COVERAGE)
        for error in coverage(blocks):
            yield f"{path}: {error}"
        if CI_BUDGET in lines or CI_BUDGET in old or (predecessor is None and not historical_budget(path)):
            for error in ci_budget(lines, blocks):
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
    changes = git("diff", "--name-status", "--find-renames", "--diff-filter=AMR", "-z",
                base, head, "--", "specifications/")
    entries = iter(changes.split(b"\0")[:-1])
    errors = []
    for status in entries:
        name = next(entries)
        path = Path(os.fsdecode(name))
        before = None
        if status.startswith(b"R"):
            before, path = path, Path(os.fsdecode(next(entries)))
        elif status == b"M":
            before = path
        predecessor = (git("show", f"{base}:{before.as_posix()}").decode("utf-8")
                       if before is not None and is_proposal(before) and is_proposal(path) else None)
        if status != b"M" or is_proposal(path):
            errors.extend(issues(path, predecessor))
    if errors:
        sys.exit("\n".join(errors))


if __name__ == "__main__":
    main(*sys.argv[1:])
