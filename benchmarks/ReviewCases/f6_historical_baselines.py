"""Run the frozen F6A historical matrix and preserve its scoped evidence."""

import argparse
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import platform
import struct
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
MATRIX = ROOT / "specifications/CONTRACTS-FV-LONG-HORIZON-matrix.json"
PUBLICATION = "historical test evidence, not for distribution"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_json(path):
    return json.loads(path.read_bytes())


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def float_word(word):
    return Fraction(struct.unpack(">d", int(word).to_bytes(8, "big"))[0])


def validate_historical(row, stdout, output):
    expected = row["expected"]
    kind = row["id"].removeprefix("historical-")
    if kind == "e1w-e":
        (line,) = stdout.read_text().splitlines()
        fields = [value.strip() for value in line.split("|")[1:-1]]
        require(fields[:7] == ["shock", "64", "0.5", "fe", "1000", "192", "fixed"],
                "unexpected E1W-E fixture")
        require(int(fields[7]) == expected["accepted_steps"] and fields[8] == expected["first_refusal"],
                "E1W-E historical prefix or refusal changed")
        return {"configuration": fields[:7], "prefix": int(fields[7]), "refusal": fields[8],
                "peak_component_upper": fields[11], "checker_seconds": float(fields[13]),
                "shadow_generation_seconds": float(fields[14])}
    if kind == "e1s":
        message = (f"verified all {expected['stage_words']} stage words, "
                   "both prefix bounds and the rejection cases")
        require(message in stdout.read_text(), "E1S native verdict missing")
        return {"words": expected["stage_words"], "prefixes": expected["positive_prefixes"]}
    if kind == "e1w-b":
        require(f"The {expected['gate_prefixes']:,} gate prefixes" in stdout.read_text(),
                "E1W-B independent comparison did not verify the frozen prefix count")
        return {"prefixes": expected["gate_prefixes"], "comparison": "exact historical oracle"}
    if kind == "ho64":
        raw = read_json(stdout)
        replays = raw["replays"]
        positive = []
        for name, replay in replays.items():
            require(replay["status"] == "accepted", f"HO64 refusal in {name}")
            trace = replay["trace"]
            positive.append({"case": name, "steps": len(trace), "precision": replay["precision"],
                             "exact_dt_sum": str(sum(float_word(step["dt_word"]) for step in trace)),
                             "weighted_l1_budget": replay["weighted_l1_budget"],
                             "width_budget": replay["width_budget"]})
        require(len({replay["method"] for replay in replays.values()}) == expected["methods"],
                "HO64 regression in method coverage")
        return {"replays": positive, "controls": len(raw["controls"]), "measurements": raw["measurements"]}
    report = read_json(output / kind / "report.json")
    cases = report["accepted"] if kind == "md64-burgers" else report
    registered = {"first-order", "muscl", "weno-js5"}
    positive = {item.get("case", item.get("method")): item for item in cases
                if item.get("case", item.get("method")) in registered}
    require(positive.keys() == registered and len(positive) == expected["methods"],
            f"{kind}: a required nonconstant method is missing")
    for item in positive.values():
        require(item["steps"] == expected["positive_steps_per_method"],
                f"{kind}: a required prefix count changed")
    fields = ("steps", "precision", "exact_dt_sum", "native_seconds",
              "replay_seconds", "dyadic_checker_milliseconds")
    metrics = {method: {field: item[field] for field in fields} for method, item in positive.items()}
    for method, record in metrics.items():
        fixture = output / kind / method
        case = read_json(fixture / "case.json")
        native = read_json(fixture / "native.json")
        width = case["mesh"]["cells"]
        cells = width if case["schema_version"] == 1 else width * width
        record["cells"] = cells
        record["planning_cfl"] = case["time"]["cfl"]
        record["maximum_native_cfl"] = str(max(float_word(step["native_max_cfl_word"])
                                               for step in native["steps"]))
        record["checker_seconds_per_cell_slot"] = (
            record["dyadic_checker_milliseconds"] / (1000 * cells * 6 * record["steps"]))
    return {"nonconstant_methods": metrics}


def command_for(command, binary_dir, output, toolchain):
    resolved = []
    for arg in command:
        if arg.startswith(".lake/build/bin/"):
            arg = str(binary_dir / Path(arg).name)
        elif arg == "baseline/toolchain":
            arg = str(toolchain)
        elif arg.startswith("baseline/"):
            arg = str(output / arg.removeprefix("baseline/"))
        resolved.append(arg)
    return resolved


def run_row(row, binary_dir, output, toolchain):
    row_name = row["id"]
    commands = row["commands"]
    exits = row["expected_exit_codes_by_command"]
    require(len(commands) == len(exits) and len(commands) > 0, f"{row_name}: incomplete command gate")
    env = os.environ | {"LC_ALL": "C", "TZ": "UTC", "LEAN_NUM_THREADS": "1",
                        "PYTHONDONTWRITEBYTECODE": "1"}
    deadline = time.monotonic() + row["wall_seconds_cap"]
    records = []
    for index, (command, accepted) in enumerate(zip(commands, exits, strict=True)):
        concrete = command_for(command, binary_dir, output, toolchain)
        stdout_target = row.get("stdout_to_file", {}).get(str(index))
        stdout = output / (f"{row_name}-{index}.stdout" if stdout_target is None
                           else stdout_target.removeprefix("baseline/"))
        stderr = output / f"{row_name}-{index}.stderr"
        time_file = output / f"{row_name}-{index}.time"
        remaining = max(0.01, deadline - time.monotonic())
        timed = ["/usr/bin/time", "-f", "%e %M", "-o", str(time_file),
                 "timeout", "--kill-after=5s", f"{remaining:.2f}", *concrete]
        with stdout.open("wb") as out, stderr.open("wb") as err:
            result = subprocess.run(timed, cwd=ROOT, env=env, stdout=out, stderr=err, check=False)
        require(result.returncode in accepted,
                f"{row_name}: exit {result.returncode} outside {accepted}. See {stderr.name}.")
        seconds, rss = time_file.read_text().splitlines()[-1].split()
        records.append({"argv": command, "exit": result.returncode, "wall_seconds": float(seconds),
                        "peak_rss_kib": int(rss), "stdout": stdout.name, "stderr": stderr.name,
                        "stdout_sha256": digest(stdout), "stderr_sha256": digest(stderr)})
    return {"commands": records, "observed": validate_historical(row, stdout, output)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--binary-dir", type=Path, default=ROOT / ".lake/build/bin")
    parser.add_argument("--toolchain", type=Path, required=True)
    parser.add_argument("--binary-source", help="Source commit of an already built historical binary set")
    parser.add_argument("--row", action="append", help="Historical matrix row ID, repeatable")
    args = parser.parse_args()
    output, binary_dir, toolchain = (p.resolve() for p in (args.output, args.binary_dir, args.toolchain))
    rows = {row["id"]: row for row in read_json(MATRIX)["rows"] if row["kind"] == "development-baseline"}
    selected = args.row or list(rows)
    require(set(selected) <= rows.keys() and len(set(selected)) == len(selected),
            "unknown or duplicate historical row")
    output.mkdir(parents=True, exist_ok=False)
    checkout = git("rev-parse", "HEAD")
    binary_source = git("rev-parse", (args.binary_source or checkout) + "^{commit}")
    binaries = sorted({Path(token).name for name in selected for command in rows[name]["commands"]
                       for token in command if token.startswith(".lake/build/bin/")})
    record = {
        "publication": PUBLICATION, "schema_version": 1, "source_commit": checkout,
        "source_tree": git("rev-parse", "HEAD^{tree}"), "binary_source_commit": binary_source,
        "matrix_sha256": digest(MATRIX), "runner": platform.platform(),
        "python": platform.python_version(),
        "executables": {name: digest(binary_dir / name) for name in binaries},
        "verified_rows": {},
    }
    receipt = output / "receipt.json"
    try:
        for name in selected:
            record["verified_rows"][name] = run_row(rows[name], binary_dir, output, toolchain)
            print(f"{name}: reproduced", flush=True)
    finally:
        record["status"] = "passed" if len(record["verified_rows"]) == len(selected) else "failed"
        receipt.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(f"F6A: {error}")
