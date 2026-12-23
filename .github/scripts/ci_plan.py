"""Plan installed contract checks from the same rows consumed by their native auditors."""

from collections import Counter
from fnmatch import fnmatchcase
import ast
import json
import math
from pathlib import Path
import re
import subprocess
import sys

CONTRACTS = {"f6": "LONG-HORIZON", "f7": "EULER-FACE", "f8": "EULER-BOUNDARY"}
RUNNERS = {"f6": "benchmarks/ReviewCases/f6_matrix.py", "f7": "benchmarks/ReviewCases/f7_matrix.py",
           "f8": "scripts/check_f8_installed.py"}
PROPOSAL = Path("specifications/Modular-CI-proposal.md")
WORKFLOWS = Path(".github/workflows")


def dependencies(runner):
    pending = [Path(runner)]
    seen = set()
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        seen.add(path)
        for node in ast.walk(ast.parse(path.read_text())):
            if isinstance(node, ast.ImportFrom):
                names = [node.module]
            elif isinstance(node, ast.Import):
                names = [alias.name for alias in node.names]
            else:
                continue
            for name in names:
                if not name or name.split(".")[0] in sys.stdlib_module_names:
                    continue
                candidates = [Path(d, name + ".py") for d in ("benchmarks/ReviewCases", "scripts")]
                matches = [f for f in candidates if f.is_file()]
                if len(matches) != 1:
                    raise ValueError(f"{path}: unresolved dependency {name}")
                pending.extend(matches)
    return {str(p) for p in seen}


def selected(paths):
    sources = {k: dependencies(runner) for k, runner in RUNNERS.items()}
    result = set()
    for path in paths:
        consumers = {k for k, files in sources.items() if path in files}
        if consumers:
            result.update(consumers)
        elif path in ("benchmarks/ReviewCases/f6_qualified_capture.py",
                      "benchmarks/ReviewCases/euler_qualified_matrix.py", "evidence/SHA256SUMS"):
            continue
        elif path.startswith("benchmarks/ReviewCases/f6_"):
            result.add("f6")
        elif match := re.fullmatch(r"\.github/workflows/(f[678])-installed-matrix.yml", path):
            result.add(match[1])
        elif match := re.match(r"specifications/fixtures/f0([678])/", path):
            result.add("f" + match[1])
        elif path.startswith("specifications/CONTRACTS-FV-") and any(v in path for v in CONTRACTS.values()):
            result.update(k for k, v in CONTRACTS.items() if v in path)
        elif path.endswith(".md") and path != str(PROPOSAL):
            continue
        else:
            # Both drivers link all three contract families. Include all Lean imports and unknown files.
            return set(CONTRACTS)
    return result


def pack(rows):
    groups = []
    seconds = 0
    for row in rows:
        cap = row["wall_seconds_cap"]
        if not 0 < cap <= 5400 or not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9_.-]*", row["id"]):
            raise ValueError(f"invalid deadline or row ID: {row['id']}")
        if not groups or len(groups[-1]) == 6 or seconds + cap > 5400:
            groups.append([])
            seconds = 0
        groups[-1].append(row["id"])
        seconds += cap
    return groups


def operations(key, row):
    counts = Counter()
    for cmd in row["commands"]:
        if any(arg.endswith("-verify") for arg in cmd):
            counts["replays"] += 1
        elif "--case" in cmd:
            counts["simulations"] += 1
        else:
            counts["controls"] += 1
    name = row["id"]
    if "fixture_from" in row:
        counts["simulations"] += 1
        counts["replays"] += int(name == "reject-forged-enclosure")
    if row["kind"] == "legacy":
        counts["simulations"] += 3 if key == "f7" else 1
    if key == "f7":
        counts["replays"] += int(name in ("tamper-speed", "missing-face", "mild-1d-ssprk3-greedy"))
        counts["controls"] += 2 * (name == "mild-2d-fe-greedy")
        counts["simulations"] += 2 * (name in ("mild-1d-fe-endpoints", "mild-2d-fe-endpoints"))
    if key == "f8" and name == "tube-1d-far-field":
        counts.update(simulations=2, replays=2, controls=2)
    return counts


def contract(key):
    prefix = f"specifications/CONTRACTS-FV-{CONTRACTS[key]}"
    matrix = Path(prefix + "-matrix.json")
    results = json.loads(Path(prefix + "-results.json").read_text())["results"]
    claims = {r["id"]: r for r in results}
    rows = [r for r in json.loads(matrix.read_text())["rows"] if r["kind"] != "development-baseline"]
    if len(claims) != len(results) or len({r["id"] for r in rows}) != len(rows):
        raise ValueError(f"{key}: duplicate obligation")
    groups = {}
    counts = Counter()
    for row in rows:
        ids = row.get("claims", [row.get("claim")])
        if not ids or not row["commands"] or any(i not in claims or
                claims[i]["acceptance_matrix"] != matrix.name for i in ids):
            raise ValueError(f"{key}: missing binding for {row['id']}")
        counts.update(operations(key, row))
    for section in (("short", "campaign") if key == "f6" else ("rows",)):
        args = [sys.executable, RUNNERS[key], "--identify"]
        if key == "f6":
            args.append(section)
        expected = json.loads(subprocess.check_output(args))
        batches = pack([r for r in rows if key != "f6" or (section == "campaign") == (r["kind"] == "campaign")])
        if not batches or Counter(expected) != Counter(i for b in batches for i in b):
            raise ValueError(f"{key}: installed inventory mismatch")
        groups[section] = batches
    return groups, counts, sum(r["wall_seconds_cap"] for r in rows) / 60


def other_jobs(stage, paths):
    files = sorted(WORKFLOWS.glob("*.y*ml"))
    # Use the hosted runner's Ruby standard library. YAML 1.1 reads the on key as true.
    flows = json.loads(subprocess.check_output([
        "ruby", "-ryaml", "-rjson", "-e",
        "puts JSON.generate(ARGV.to_h { |f| [f, YAML.safe_load(File.read(f))] })", *files]))
    def read(path):
        return flows[str(path)]
    def expand(flow):
        total = 0
        for job in flow["jobs"].values():
            if "uses" in job:
                target = Path(job["uses"])
                if target.name in {f"{k}-installed-matrix.yml" for k in CONTRACTS}:
                    continue
                total += expand(read(target))
                continue
            axes = job.get("strategy", {}).get("matrix", {})
            if not isinstance(axes, dict) or {"include", "exclude"} & axes.keys() or any(
                    not isinstance(axis, list) for axis in axes.values()):
                raise ValueError("unbudgeted dynamic matrix")
            total += math.prod(map(len, axes.values()))
        return total
    jobs = {}
    branch = "main" if stage == "Release" else "develop"
    event = "push" if stage == "Push" else "pull_request"
    for path in files:
        flow = read(path)
        events = flow.get("true", flow.get("on"))
        if event not in events or path.name == "installed.yml":
            continue
        trigger = events[event] or {}
        if branch not in trigger.get("branches", [branch]):
            continue
        patterns = trigger.get("paths", ["**"])
        if any(fnmatchcase(p, pat) for pat in patterns for p in paths):
            jobs[path.stem] = expand(flow)
    return jobs


def budget(stage, plans, others):
    batches = sum(len(b) for groups, _, _ in plans.values() for b in groups.values())
    counts = sum((c for _, c, _ in plans.values()), Counter())
    minutes = sum(t for _, _, t in plans.values()) + batches * 10 + 250 * len(plans)
    jobs = batches + 3 * len(plans) + sum(others.values()) + int(stage in ("Component", "Candidate"))
    limits = re.search(rf"^- {stage}: jobs=(\d+) runs=(\d+) runner-min=(\d+)$", PROPOSAL.read_text(), re.M)
    max_jobs, max_runs, max_minutes = map(int, limits.groups())
    if (batches > 48 or minutes + 90 > 4500 or jobs > max_jobs or counts.total() > max_runs
            or (stage != "Push" and jobs * 360 > max_minutes)):
        raise ValueError(f"CI budget exceeded: jobs={jobs}, batches={batches}, {counts}, minutes={minutes}")
    return dict(jobs=jobs, batches=batches, installed=counts, installed_minutes=minutes,
                other_jobs=others, runner_min_ceiling=max_minutes,
                three_simultaneous_jobs=3 * jobs, three_simultaneous_installed_minutes=3 * minutes)


def plan(stage, paths):
    targets = set() if stage == "Push" else set(CONTRACTS) if stage == "Release" else selected(paths)
    plans = {k: contract(k) for k in sorted(targets)}
    summary = budget(stage, plans, other_jobs(stage, paths or ["*"]))
    print(json.dumps(summary, sort_keys=True), file=sys.stderr)
    return plans


if __name__ == "__main__":
    stage, *paths = sys.argv[1:]
    if stage == "template":
        print("## CI budget\n")
        print("- Baseline: <measured attempt, timing, memory and storage>")
        print("- Evidence: <add Bind records for each ID, justify marginal cost>")
        print("- Preflight: <check the combined plan for all active PRs>")
        for event in ("Push", "Component", "Candidate", "Release"):
            plan(event, paths)
            print(re.search(rf"^- {event}: .*", PROPOSAL.read_text(), re.M)[0])
    elif stage in CONTRACTS:
        plans = {k: contract(k) for k in CONTRACTS}
        budget("Release", plans, other_jobs("Release", ["*"]))
        for key, groups in plans[stage][0].items():
            print(key + "=" + json.dumps([json.dumps(group) for group in groups], separators=(",", ":")))
    else:
        if paths and paths[0] == "--base":
            paths = subprocess.check_output(["git", "diff", "--no-renames", "--name-only", "-z",
                                             paths[1], "HEAD"]).decode().split("\0")[:-1]
        plans = plan(stage, paths)
        for k in CONTRACTS:
            print(f"{k}={str(k in plans).lower()}")
