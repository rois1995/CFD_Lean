"""Run frozen F6 commands against a staged installation, outside the source tree."""

import argparse
import errno
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import time

import e1e_euler_oracle as euler_oracle
import e1w_euler_basis_oracle as euler_intervals
import high_order_binary64_oracle as burgers_oracle

from f6_historical_baselines import MATRIX, ROOT, digest, read_json, require
from f6_shock_trace import audit as audit_shock, canonical_sha256, mutate_window, rational_word

BINARY_NAMES = ("fv1d", "fv2d", "cfdlean-f6-replay")
SOURCE_FIXTURES = ROOT / "specifications/fixtures/f06"
SHARE = Path("share/cfdlean/f6")
TRACE_CAP = 256 * 1024 * 1024


def write_json(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")


def stage_install(root, binary_dir, rows):
    root.mkdir()
    (root / "bin").mkdir()
    (root / SHARE).mkdir(parents=True)
    for name in BINARY_NAMES:
        shutil.copy2(binary_dir / name, root / "bin" / name)
    for name in {Path(row["case"]).name for row in rows if row.get("case")}:
        shutil.copy2(SOURCE_FIXTURES / name, root / SHARE / name)


def validate_matrix(matrix):
    rows = matrix["rows"]
    ids = {row["id"] for row in rows}
    require(len(ids) == len(rows), "duplicate acceptance row")
    result_map = read_json(MATRIX.with_name("CONTRACTS-FV-LONG-HORIZON-results.json"))
    claims = {record["id"] for record in result_map["results"]}
    require({row["claim"] for row in rows} == claims, "result map and dispatch matrix disagree")
    for row in rows:
        commands = row["commands"]
        expected = row["expected_exit_codes_by_command"]
        require(commands and len(commands) == len(expected) and all(expected), f"missing commands for {row['id']}")
        if row["kind"] == "development-baseline":
            continue
        require(all(Path(command[0]) in {Path("bin") / name for name in BINARY_NAMES} for command in commands),
                f"{row['id']} commands leave the installed surface")
        if row.get("case"):
            case = Path(row["case"])
            require(case.parent == SHARE and (SOURCE_FIXTURES / case.name).is_file(),
                    f"missing installed case {case}")
    require(sum(row["wall_seconds_cap"] for row in rows) + matrix["limits"]["shared_build_and_install_wall_seconds_cap"]
            == matrix["limits"]["all_job_time_seconds_cap"], "matrix and aggregate wall budget disagree")


def index_paths(directory):
    manifest = read_json(directory / "manifest.json")
    payload = manifest["payload"]
    require(canonical_sha256(payload) == manifest["sha256"], "manifest digest mismatch")
    for i, entry in enumerate(payload["segments"]):
        require(entry["index"] == i, "manifest order mismatch")
        path = directory / f"segment-{i}.json"
        segment = read_json(path)
        require(canonical_sha256(segment["payload"]) == segment["sha256"] == entry["sha256"],
                "segment identity mismatch")
        yield path, segment


def rechain(directory, segments):
    header = read_json(directory / "checkpoint.json")
    previous = canonical_sha256(header)
    manifest = {"schema_version": 1, "checkpoint_sha256": previous, "segments": []}
    for path, segment in segments:
        payload = segment["payload"]
        payload["predecessor_sha256"] = previous
        previous = canonical_sha256(payload)
        segment["sha256"] = previous
        manifest["segments"].append({"index": len(manifest["segments"]), "sha256": previous})
        write_json(path, segment)
    write_json(directory / "manifest.json", {"sha256": canonical_sha256(manifest), "payload": manifest})


def mutate(row_id, source, destination, install):
    if row_id == "reject-shock-window-metadata":
        mutate_window(source, destination)
        return
    shutil.copytree(source, destination)
    segments = list(index_paths(destination))
    first = segments[0][1]["payload"]["steps"]
    if row_id == "reject-swap-two-segments":
        paths, records = zip(*segments, strict=True)
        segments = list(zip(paths, [records[1], records[0], *records[2:]], strict=True))
    elif row_id == "reject-remove-segment":
        segments[1][0].unlink()
        return
    elif row_id == "reject-duplicate-segment":
        path = destination / "manifest.json"
        value = read_json(path)
        payload = value["payload"]
        payload["segments"].insert(1, dict(payload["segments"][0]))
        value["sha256"] = canonical_sha256(payload)
        write_json(path, value)
        return
    elif row_id == "reject-empty-segment":
        segments[1][1]["payload"]["steps"] = []
    elif row_id == "reject-truncate-stage":
        del first[0]["slots"][3]
    elif row_id in ("reject-wrong-stage-word", "reject-wrong-hash"):
        first[1]["slots"][3][0][0] = str(int(first[1]["slots"][3][0][0]) + 1)
        if row_id == "reject-wrong-hash":
            write_json(*segments[0])
            return
    elif row_id in ("reject-foreign-executable", "reject-foreign-geometry"):
        path = destination / "checkpoint.json"
        value = read_json(path)
        if row_id == "reject-foreign-executable":
            value["executable_sha256"] = digest(install / "bin/fv2d")
        else:
            value["native"]["geometry"] = "foreign-geometry"
        write_json(path, value)
    elif row_id == "reject-foreign-case":
        return
    elif row_id == "reject-wrong-clock":
        payload = segments[1][1]["payload"]
        payload["input_clock_word"] = str(int(payload["input_clock_word"]) + 1)
    elif row_id == "reject-forged-enclosure":
        path = destination / "enclosure-witness.json"
        value = read_json(path)
        witness = value["payload"]["enclosures"][0]
        boxes = witness["boxes"]
        require(any(left != right for left, right in boxes), "forgery target is already point-valued")
        stage = first[-1]["output"]
        grid = 2 ** witness["precision_bits"]
        for i, word in enumerate(word for cell in stage for word in cell):
            point = rational_word(word) * grid
            require(point.denominator == 1, "observed word is not on the witness grid")
            boxes[i] = [str(point.numerator)] * 2
        value["sha256"] = canonical_sha256(value["payload"])
        write_json(path, value)
        return
    elif row_id == "reject-forged-endpoint":
        changed = str(int(first[-1]["output"][0][0]) + 1)
        first[-1]["output"][0][0] = changed
        first[-1]["slots"][-1][0][0] = changed
        following = segments[1][1]["payload"]["steps"][0]
        following["input"][0][0] = changed
        following["slots"][0][0][0] = changed
    elif row_id in ("reject-precision-downgrade", "reject-precision-over-cap"):
        segments[1][1]["payload"]["initial_precision_bits"] = 160 if row_id.endswith("downgrade") else 8193
    elif row_id == "reject-trace-over-cap":
        with segments[0][0].open("wb") as stream:
            stream.truncate(TRACE_CAP + 1)
        return
    else:
        raise ValueError(f"unimplemented frozen mutation {row_id}")
    rechain(destination, segments)


def timed_run(command, install, evidence, label, deadline, memory_mib):
    remaining = deadline - time.monotonic()
    require(remaining > 0, f"{label} spent the row budget before launching")
    stdout = evidence / f"{label}.stdout"
    stderr = evidence / f"{label}.stderr"
    report = evidence / f"{label}.time"
    with stdout.open("wb") as out, stderr.open("wb") as err:
        def memory_limit():
            limit = memory_mib * 1024 * 1024
            resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
        begin = time.monotonic()
        result = subprocess.run(
            ["/usr/bin/time", "-f", "%e %M", "-o", str(report), "timeout", "--kill-after=5s",
             f"{remaining:.3f}", *command], cwd=install, stdout=out, stderr=err, check=False,
            env=os.environ | {"LC_ALL": "C", "TZ": "UTC", "LEAN_NUM_THREADS": "1"}, preexec_fn=memory_limit,
        )
    code = result.returncode
    timed_out = code == 124 or (code == 128 + signal.SIGKILL and time.monotonic() - begin >= remaining)
    if timed_out:
        progress = []
        for line in stderr.read_text().splitlines():
            try:
                point = json.loads(line)
            except json.JSONDecodeError:
                continue
            if isinstance(point, dict) and "phase" in point and "route" in point:
                progress.append(point)
        output = {"status": "resource-exhausted", "reason": "wall-clock-cap", "progress": progress,
                  "first_stop": progress[-1] if progress else None}
        code = 4
    else:
        output = read_json(stdout)
    seconds, rss = report.read_text().splitlines()[-1].split()
    return code, output, {"argv": command, "exit": code, "wall_seconds": float(seconds),
                         "peak_rss_kib": int(rss), "stdout_sha256": digest(stdout),
                         "stderr_sha256": digest(stderr), "timed_out": timed_out}


def audit_native(directory, command, install, expected, complete=True):
    checkpoint = read_json(directory / "checkpoint.json")
    native = checkpoint["native"]
    require(checkpoint["case_sha256"] == digest(install / command[command.index("--case")+1]), "case hash mismatch")
    require(checkpoint["executable_sha256"] == digest(install / command[0]), "executable hash mismatch")
    header_id = canonical_sha256(checkpoint)
    prior = checkpoint["initial"]
    clock = Fraction(0)
    count = 0
    words = hashlib.sha256()
    native_peak_cfl = Fraction(0)
    fixed_dt = rational_word(checkpoint["fixed_dt_word"])
    for _, segment in index_paths(directory):
        payload = segment["payload"]
        require(payload["predecessor_sha256"] == header_id and payload["start"] == count,
                "segment linkage mismatch")
        require(Fraction(payload["exact_start"]) == clock == rational_word(payload["input_clock_word"]),
                "segment entry clocks differ")
        for stage in payload["steps"]:
            slots = stage["slots"]
            require(len(slots) == 6 and len(stage["fe_visits"]) == 3, "missing stage or forward visit")
            require(prior == slots[0] == stage["input"] and slots[-1] == stage["output"], "native word mismatch")
            require(rational_word(stage["dt_word"]) == fixed_dt, "changed timestep")
            if native["driver"] == "fv1d" and native["model"] == "burgers":
                for visit in stage["fe_visits"]:
                    words_in = slots[visit["input_slot"]]
                    if native["reconstruction"] == "muscl":
                        u = [float(rational_word(cell[0])) for cell in words_in]
                        signs = [(u[i] - u[i-1]) * (u[(i+1) % len(u)] - u[i]) > 0
                                 for i in range(len(u))]
                        require(visit["spatial_branches"] == signs, "native van Leer decision differs")
                    elif native["reconstruction"] == "weno-js5":
                        require(visit["spatial_branches"] == "all-weno-points-used", "missing native WENO branch")
            times = [Fraction(visit["exact_input_time"]) for visit in stage["fe_visits"]]
            require(times == [clock, clock + fixed_dt, clock + fixed_dt / 2], "wrong visit clocks")
            clock += fixed_dt
            count += 1
            require(stage["number"] == count and rational_word(stage["time_word"]) == clock,
                    "ordered native clocks differ")
            native_peak_cfl = max(native_peak_cfl, rational_word(stage["native_max_cfl_word"]))
            words.update(canonical_sha256(stage).encode())
            prior = stage["output"]
        header_id = segment["sha256"]
        require(Fraction(payload["exact_end"]) == clock == rational_word(payload["output_clock_word"])
                and payload["end"] == count, "segment exit clocks differ")
    if complete:
        require(count == checkpoint["requested_steps"] == expected["requested_steps"], "wrong capture depth")
        if "exact_time" in expected:
            require(clock == Fraction(expected["exact_time"]), "wrong case horizon")
    if "segment_steps" in expected:
        require(checkpoint["segment_steps"] == expected["segment_steps"], "wrong segment size")
    require(checkpoint["initial_precision_bits"] == expected["initial_precision_bits"], "wrong initial precision")
    if "requested_method" in expected:
        method = native["reconstruction"]
        method = "muscl-vanleer" if method == "muscl" else method
        require(method == expected["requested_method"] and native["flux"] == "rusanov", "wrong native dispatch")
    if "min_genesis_and_terminal_component_variation_exclusive" in expected:
        threshold = Fraction(expected["min_genesis_and_terminal_component_variation_exclusive"])
        for frame in checkpoint["initial"], prior:
            columns = [tuple(map(rational_word, entries)) for entries in zip(*frame, strict=True)]
            require(max(max(column) - min(column) for column in columns) > threshold, "constant trajectory")
    return {"recorded_steps": count, "exact_time": str(clock), "ordered_stage_words_sha256": words.hexdigest(),
            "native_maximum_cfl": str(native_peak_cfl), "last_segment_sha256": header_id,
            "trace_bytes": sum(item.stat().st_size for item in directory.glob("*.json"))}


def audit_effective_muscl(directory, report, expected):
    """Use exactly decoded genesis and first forward slot for the flux control."""
    header = read_json(directory / "checkpoint.json")
    native = header["native"]
    require((native["driver"], native["model"], native["reconstruction"]) == ("fv1d", "burgers", "muscl"),
            "effective transfer check requires native Burgers MUSCL")
    step = next(index_paths(directory))[1]["payload"]["steps"][0]
    states = [rational_word(cell[0]) for cell in step["slots"][0]]
    observed = [rational_word(cell[0]) for cell in step["slots"][1]]
    dt = rational_word(step["dt_word"])
    dx = rational_word(native["width_words"][0])
    slopes = []
    for i, state in enumerate(states):
        backward = state - states[i - 1]
        forward = states[(i + 1) % len(states)] - state
        product = backward * forward
        slopes.append(2 * product / (backward + forward) if product > 0 else Fraction(0))

    def flux(left, right):
        return (left**2 + right**2) / 4 - max(abs(left), abs(right)) * (right - left) / 2

    low, high = [], []
    for i, state in enumerate(states):
        j = (i + 1) % len(states)
        low.append(flux(state, states[j]))
        high.append(flux(state + slopes[i] / 2, states[j] - slopes[j] / 2))
    differences = [abs(a - b) for a, b in zip(low, high, strict=True)]
    threshold = Fraction(expected["minimum_absolute_transfer_difference"])
    differing = sum(delta >= threshold for delta in differences)
    require(differing >= expected["minimum_effective_high_order_transfers_different_from_first_order"],
            "too few effective high-order transfers at the frozen threshold")
    limit = Fraction(report["max_component_error_upper"])
    high_error = max(abs(word - (state - dt / dx * (high[i] - high[i - 1])))
                     for i, (state, word) in enumerate(zip(states, observed, strict=True)))
    low_error = max(abs(word - (state - dt / dx * (low[i] - low[i - 1])))
                    for i, (state, word) in enumerate(zip(states, observed, strict=True)))
    require(high_error <= limit < low_error, "native forward visit does not discriminate MUSCL from first order")
    return {"step": 1, "input_slot": 0, "differing_faces": differing,
            "maximum_flux_difference": str(max(differences)), "muscl_component_error": str(high_error),
            "first_order_component_error": str(low_error)}


def first_forward_error(directory, report):
    header = read_json(directory / "checkpoint.json")
    native = header["native"]
    if native["driver"] != "fv1d":
        return None
    row = next(index_paths(directory))[1]["payload"]["steps"][0]
    dx = rational_word(native["width_words"][0])
    dt = rational_word(row["dt_word"])
    final = [rational_word(word) for cell in row["slots"][1] for word in cell]
    initial = [tuple(map(rational_word, cell)) for cell in row["slots"][0]]
    method = native["reconstruction"]
    model = native["model"]
    reference = []
    if model == "euler" and method == "first-order":
        grid = euler_intervals.interval_grid(256)
        gamma = grid.point(rational_word(native["gamma_word"]))
        box = [tuple(map(grid.point, cell)) for cell in initial]
        advanced = euler_oracle.euler(grid.point(dx), grid.point(dt), box, gamma, grid.point,
                                      euler_intervals.Interval.sqrt, euler_intervals.audit,
                                      euler_intervals.Interval.max_hull)
        reference = [(Fraction(value.lo, grid.grid), Fraction(value.hi, grid.grid))
                     for cell in advanced for value in cell]
    elif model == "burgers" and method == "first-order":
        states = [cell[0] for cell in initial]
        def flux(left, right):
            return (left**2 + right**2) / 4 - max(abs(left), abs(right)) * (right - left) / 2
        transfers = [flux(left, right) for left, right in zip(states, states[1:] + states[:1], strict=True)]
        reference = [(q, q) for q in (state - dt / dx * (transfers[i] - transfers[i-1])
                                      for i, state in enumerate(states))]
    elif model == "burgers" and method in {"muscl", "weno-js5"}:
        scheme = burgers_oracle.MUSCL if method == "muscl" else burgers_oracle.WENO
        epsilon = 0 if method == "muscl" else rational_word(native["weno_epsilon_word"])
        box = [burgers_oracle.Box.point(cell[0]) for cell in initial]
        advanced = burgers_oracle.euler(box, dt, dx, scheme, epsilon)
        reference = [(value.lo, value.hi) for value in advanced]
    else:
        return None
    upper = [max(abs(word - lower), abs(word - higher))
             for word, (lower, higher) in zip(final, reference, strict=True)]
    weighted = dx * sum(upper)
    peak = max(upper)
    require(weighted <= Fraction(report["weighted_l1_upper"]) and peak <= Fraction(report["max_component_error_upper"]),
            "independent first forward enclosure exceeds the reported discrepancy")
    return {"weighted_l1_upper": str(weighted), "max_component_error_upper": str(peak)}


def audit_report(report, expected):
    require(report["status"] == "certified" and report["prefix"] == expected["requested_steps"],
            "required native trajectory is uncertified")
    require(Fraction(report["exact_time"]) == Fraction(expected["exact_time"]), "wrong verified horizon")
    if "actual_method_matches_request" in expected:
        require(report["actual_method"] == expected["requested_method"] == report["requested_method"]
                and report["fallback"] is None, "silent dispatch change")
    for key in ("weighted_l1_upper", "max_component_error_upper", "stage_cfl_upper"):
        if key in expected:
            require(Fraction(report[key]) <= Fraction(expected[key]), f"exceeded {key}")
    if "max_width_upper" in expected:
        require(Fraction(report["max_width"]) <= Fraction(expected["max_width_upper"]), "exceeded max width")
    if "density_and_pressure_floor" in expected:
        floor = Fraction(expected["density_and_pressure_floor"])
        require(Fraction(report["density_lower"]) >= floor and Fraction(report["pressure_lower"]) >= floor,
                "missing thermodynamic margin")


def audit_stop_metrics(output, command, install, expected, trace, elapsed):
    point = output.get("first_stop")
    require(isinstance(point, dict), "campaign stop without a reported prefix, stage, route, time and precision")
    case = read_json(install / command[2])
    reconstruction = case["scheme"]["reconstruction"]
    if isinstance(reconstruction, dict):
        reconstruction = reconstruction["kind"]
    if reconstruction in {"muscl-vanleer", "muscl-van-leer"}:
        reconstruction = "muscl"
    route = {"driver": Path(command[0]).name, "model": case["model"]["name"],
             "reconstruction": reconstruction}
    phase = "capture" if "--f6-capture" in command else "replay"
    require(point["phase"] == phase and point["route"] == route and point["stage"], "wrong campaign stop route or stage")
    prefix = point["prefix"]
    require(0 <= prefix <= expected["requested_steps"] and
            Fraction(point["exact_time"]) == prefix * Fraction(case["segmented_certificate"]["fixed_dt"]),
            "campaign stop clock differs from its prefix")
    require(point["slot"] is None or 0 <= point["slot"] < 6, "unknown campaign stage slot")
    require(0 <= point["elapsed_attempt_milliseconds"] <= 1000 * (elapsed + 1), "wrong campaign stop duration")
    if trace is not None:
        require(prefix <= trace["recorded_steps"], "campaign stop refers to unpublished stages")
    if phase == "capture":
        require(point["precision_bits"] == 53, "capture stop has the wrong machine precision")
        if output["reason"] == "trace-cap":
            require(point["stage"] == "before-segment-publication" and trace is not None and
                    prefix == trace["recorded_steps"] < output["attempted_segment_end"] and
                    output["initial_replay_precision_bits"] == expected["initial_precision_bits"],
                    "trace-size stop is missing a committed segment or next endpoint")
    else:
        ladder = [1024, 1536, 3072, 6144, 8192] if reconstruction == "weno-js5" else [160, 320, 640, 1280, 2560, 5120, 8192]
        require(point["precision_bits"] in ladder and point["precision_bits"] >= expected["initial_precision_bits"],
                "replay stop has the wrong interval precision")
        if point["stage"] != "attempt-entry":
            require(point["metrics"]["prefix"] == prefix and all(key in point["metrics"] for key in
                    ("max_width", "weighted_l1_upper", "max_component_error_upper", "stage_cfl_upper")),
                    "replay stop is missing measured state bounds")


def linked_copy(source, destination):
    try:
        os.link(source, destination)
    except OSError as error:
        if error.errno != errno.EXDEV:
            raise
        shutil.copy2(source, destination)


def compare_receipts(matrix, directory):
    rows = {row["id"] for row in matrix["rows"] if row["kind"] != "development-baseline"}
    receipts = [read_json(path) for path in directory.rglob("receipt.json")]
    verified = {receipt["row"]: receipt for receipt in receipts}
    require(len(receipts) == len(verified) and set(verified) == rows, "incomplete or duplicated installed coverage")
    for item in matrix["comparison_pairs"]:
        audits = [verified[name]["native_audit"] for name in item["ids"]]
        times = [Fraction(audit["exact_time"]) for audit in audits]
        words = {audit["ordered_stage_words_sha256"] for audit in audits}
        if item["comparison"].startswith("exact saved native words"):
            require(len(words) == 1 and len(set(times)) == 1, "segmentation changed the native trajectory")
        elif item["comparison"].startswith("same final physical time"):
            require(times[0] == times[1] and len(words) == 2, "time-halving comparison was not realized")
        elif item["comparison"].startswith("same dt, doubled time"):
            require(times[1] == 2 * times[0] and len(words) == 2, "time-doubling comparison was not realized")
        else:
            raise ValueError(f"unimplemented frozen comparison {item['comparison']}")
    return {"installed_rows": len(verified), "cross_row_comparisons": len(matrix["comparison_pairs"])}


def run_row(row, rows, installation, evidence, memory):
    evidence.mkdir()
    with tempfile.TemporaryDirectory(prefix="cfdlean-f6-installed-") as tmp:
        install = Path(tmp) / "product"
        shutil.copytree(installation, install, copy_function=linked_copy)
        commands = row["commands"]
        deadline = time.monotonic() + row["wall_seconds_cap"]
        outputs = []
        metrics = []
        if "fixture_from" in row:
            source_row = rows[row["fixture_from"]]
            seed = "seed"
            source_cmd = source_row["commands"][0][:3]
            code, _, record = timed_run([*source_cmd, "--f6-capture", seed], install, evidence, "seed", deadline, memory)
            require(code == 0, "fixture capture failed")
            metrics.append(record)
            if row["id"] == "reject-forged-enclosure":
                code, _, record = timed_run([*source_cmd, "--f6-verify", seed], install, evidence,
                                            "seed-verify", deadline, memory)
                require(code == 0, "fixture verification failed")
                metrics.append(record)
            target = commands[0][4]
            (install / target).parent.mkdir(exist_ok=True)
            mutate(row["id"], install / seed, install / target, install)
        kind = row["kind"]
        for i, (command, accepted) in enumerate(zip(commands, row["expected_exit_codes_by_command"], strict=True)):
            if kind == "interruption" and i == 1:
                directory = install / command[4]
                original = digest(directory / "checkpoint.json")
                (directory / ".pending-interrupted").mkdir()
                (directory / ".pending-interrupted/entry").write_text('{"truncated":')
            code, value, record = timed_run(command, install, evidence, str(i), deadline, memory)
            require(code in accepted, f"{row['id']} command {i} returned {code}, expected {accepted}: {value.get('reason')}")
            outputs.append(value)
            metrics.append(record)
            if kind == "campaign" and i == 0 and code == 4:
                # A trace-size stop can leave a testable committed prefix.
                # A wall-time stop has already consumed the entire row budget.
                if not (install / command[4] / "manifest.json").is_file() or time.monotonic() >= deadline:
                    break
        expected = row.get("expected", {})
        final = outputs[-1]
        audit = None
        if row.get("expected_reason"):
            require(final["reason"] == row["expected_reason"] and final.get("prefix", 0) == 0,
                    f"wrong refusal for {row['id']}")
        elif kind == "installed":
            audit_report(outputs[2], expected)
            require(outputs[0]["status"] == outputs[1]["status"] == outputs[3]["status"] == "unverified",
                    "capture was advertised as certified")
            audit = audit_native(install / commands[2][4], commands[2], install, expected)
            again = audit_native(install / commands[3][4], commands[3], install, expected)
            require(audit["ordered_stage_words_sha256"] == again["ordered_stage_words_sha256"],
                    "resume changes the actual stages")
            require(audit["last_segment_sha256"] == outputs[2]["last_segment_sha256"],
                    "comparison and certificate have different traces")
            audit["independent_first_forward"] = first_forward_error(install / commands[2][4], outputs[2])
            if "minimum_effective_high_order_transfers_different_from_first_order" in expected:
                audit["effective_muscl"] = audit_effective_muscl(install / commands[2][4], outputs[2], expected)
            if row["id"] == "e1-moving-shock-trace":
                require(outputs[2]["pde_error_status"] == "not_computed" and outputs[2]["boundary_validity"] == "pending",
                        "unexpected PDE status")
                audit["shock"] = audit_shock(install / commands[2][2], install / commands[2][0],
                                             install / commands[2][4], install / commands[3][4])
        elif kind == "interruption":
            require(digest(install / commands[2][4] / "checkpoint.json") == original, "published root was rewritten")
            require(outputs[0]["prefix"] == expected["resume_from_verified_steps"] and
                    final["status"] == "certified" and final["prefix"] == expected["certified_steps"],
                    "failed interruption recovery")
            require((install / commands[2][4] / ".pending-interrupted/entry").read_text() == '{"truncated":',
                    "unpublished bytes were consumed")
        elif kind == "installed-experiment":
            require(final["status"] == "experimental" and final["strategy"] == expected["experimental_strategy"]
                    and final["guarantee_without_witness"] is False, "wrong experimental dispatch")
        elif kind == "campaign":
            directory = install / commands[0][4]
            if (directory / "manifest.json").is_file():
                audit = audit_native(directory, commands[0], install, expected,
                                     complete=outputs[0]["capture_status"] == "complete"
                                     if "capture_status" in outputs[0] else False)
            if expected.get("require_metrics_for_first_refusal"):
                for output, command, record in zip(outputs, commands[:len(outputs)], metrics, strict=True):
                    if output["status"] in {"resource-exhausted", "inconclusive", "refused"}:
                        audit_stop_metrics(output, command, install, expected, audit, record["wall_seconds"])
            if final["status"] == "certified":
                audit_report(final, expected)
            else:
                require(final["status"] in {"resource-exhausted", "inconclusive", "refused", "partial"}
                        and final.get("reason"), "unclassified campaign stop")
                if final["status"] == "partial":
                    require(outputs[0]["status"] == "resource-exhausted" and audit is not None
                            and final["recorded_prefix"] == audit["recorded_steps"]
                            and final["prefix"] == audit["recorded_steps"],
                            "partial arithmetic report is not bound to the committed resource-limited prefix")
            required = dict(zip(expected["observe_prefixes"], map(Fraction, expected["certified_times_at_observations"]),
                                strict=True))
            for point in final.get("milestones", []):
                require(Fraction(point["exact_time"]) == required[point["prefix"]], "wrong campaign observation clock")
            if final["status"] == "certified":
                require({point["prefix"] for point in final["milestones"]} == set(required),
                        "certified campaign misses a registered observation")
        else:
            raise ValueError(f"unhandled matrix kind {kind}")
        write_json(evidence / "receipt.json", {"row": row["id"], "observed": outputs, "metrics": metrics,
                                                "native_audit": audit})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--identify", choices=("short", "campaign"))
    parser.add_argument("--stage", type=Path)
    parser.add_argument("--binary-dir", type=Path, default=ROOT / ".lake/build/bin")
    parser.add_argument("--audit-receipts", type=Path)
    parser.add_argument("--row")
    parser.add_argument("--install", type=Path)
    parser.add_argument("--evidence", type=Path)
    args = parser.parse_args()
    matrix = read_json(MATRIX)
    validate_matrix(matrix)
    rows = {row["id"]: row for row in matrix["rows"] if row["kind"] != "development-baseline"}
    if args.identify:
        print(json.dumps([name for name, row in rows.items()
                          if (row["kind"] == "campaign") == (args.identify == "campaign")]))
    elif args.audit_receipts:
        print(json.dumps(compare_receipts(matrix, args.audit_receipts)))
    elif args.stage:
        stage_install(args.stage, args.binary_dir, rows.values())
    else:
        require(args.row in rows and args.install is not None and args.evidence is not None, "missing row or paths")
        run_row(rows[args.row], rows, args.install.resolve(), args.evidence.resolve(), matrix["limits"]["rss_mib"])
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as error:
        sys.exit(f"F6 matrix failed: {error}")
