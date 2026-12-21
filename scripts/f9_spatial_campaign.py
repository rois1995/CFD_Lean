"""Measure four-grid slope and face activity on the installed Euler executable."""

import argparse
import getpass
import json
from pathlib import Path
import re
import runpy
import subprocess
import time

from f9_affine_geometry import validate_geometry
from check_f9_installed import TOL, canonical, decoded, digest_path
from check_f9_reconstruction_blend import check_weak_seed_trace
from f9_smooth_contact import SIZES, first_visit, make_case, resolved_slopes, spatial_row
from f9_spatial_allocation import allocate


FROZEN = Path(__file__).resolve().parents[1] / "specifications/fixtures/f09"
MAPPED_GENERATOR = Path(__file__).with_name("f09-affine-refinement-fixtures.py")


def run_visit(binary, case, run, action, scope, limit=3600, expansion=None, batch_output=None):
    source = json.loads(case.read_bytes())
    capture = action == "capture"
    if capture:
        args = ["--output", str(run)]
        if source["evidence"]["kind"] == "f9-spatial-v1":
            args.insert(0, "--f9-spatial")
    else:
        args = ["--f9-verify", str(run)]
        if expansion is not None:
            index, directory = expansion
            args.extend(("--f9-expand-step",str(index),"--output",str(directory)))
        if batch_output is not None:
            assert expansion is None
            args.extend(("--f9-expand-all-steps","--output",str(batch_output)))
    command = [*scope, "/bin/bash", "-c",
        f'/usr/bin/time -f "max_rss_kib %M" /usr/bin/timeout {limit} "$@"; rc=$?; '
        'path=$(cut -d: -f3 /proc/self/cgroup); cat "/sys/fs/cgroup$path/memory.peak"; exit "$rc"',
        "f9", str(binary), "--case", str(case), *args]
    log = case.with_suffix(f".{action}.log")
    start = time.monotonic()
    with log.open("w") as stream:
        process = subprocess.run(command, cwd=case.parent, stdout=stream, stderr=subprocess.STDOUT, check=False)
    wall = time.monotonic() - start
    records = [json.loads(line) for line in log.read_text().splitlines() if line.startswith("{")]
    response = records[-1] if records else {}
    if process.returncode:
        return response | {"exit": process.returncode}, None
    status = "complete" if capture else "verified"
    if response.get("status") != status:
        raise ValueError(f"{log}: missing native {status} verdict")
    rss = re.search(r"^max_rss_kib (\d+)$", log.read_text(), re.M)
    return response, {"wall_seconds": wall, "max_rss_kib": int(rss[1]),
                      "cgroup_bytes": int(log.read_text().splitlines()[-1])}


def same_site_fraction(stage):
    faces = stage["reconstruction_blend"]["interior"]
    pairs = ((face["applied_transfer_words"], face["low"]["transfer_words"]) for face in faces)
    return sum(any(abs(a-b) > TOL*max(1, abs(a), abs(b))
                   for a, b in zip(map(decoded, applied), map(decoded, low), strict=True))
               for applied, low in pairs) / len(faces)


def scope_command(user, memory=8192):
    limit = ["--scope", "--quiet", "--expand-environment=no", "-p", f"MemoryMax={memory}M", "-p", "MemorySwapMax=0"]
    if user:
        return ["systemd-run", "--user", *limit]
    return ["sudo", "systemd-run", *limit, "sudo", "-u", getpass.getuser()]


def check_spatial(install, target, chart, method, correction, user_scope):
    scope = scope_command(user_scope)
    mapped = chart.startswith("oblique-")
    dimension = 1 if chart == "line" else 2
    binary = install / "bin" / f"fv{dimension}d"
    binary_digest = digest_path(binary)
    if mapped:
        if digest_path(MAPPED_GENERATOR) != "c0c65b3d0c13fadc5aca94331c35646420a596b4518f29b5b241c00c43e2f887":
            raise ValueError("mapped generator differs from the frozen source")
        manifest = FROZEN / "affine-refinement-fixtures-v1.sha.json"
        if digest_path(manifest) != "19ade630696c86e7d050ad6815c54099eb23d3e856373108f9ed6b41b01180f5":
            raise ValueError("mapped manifest differs from the frozen source")
        mapped_case = runpy.run_path(str(MAPPED_GENERATOR))["case"]
        hashes = json.loads(manifest.read_bytes())
    target.mkdir()
    readouts, rows = {}, []
    for size in SIZES:
        if size == 128 and dimension == 2:
            gate = allocate(readouts[32], readouts[64])
            (target / "allocation-128.json").write_bytes(canonical(gate))
            if not gate["allowed"]:
                raise RuntimeError(f"{chart} {method} {correction}: frozen allocation rule refused 128²")
        readouts[size] = {}
        for order, selection in (("first-order", None), (method, correction)):
            if mapped:
                original = None if selection == "blend-reconstruction" else selection
                case = mapped_case(chart, size, order, original)
                frozen_name = f"{chart}-{size}-{order}-{original or 'raw'}.json"
                from hashlib import sha256
                if sha256(canonical(case)).hexdigest() != hashes[frozen_name]:
                    raise ValueError(f"{frozen_name}: generated bytes differ")
                if selection == "blend-reconstruction":
                    case["scheme"]["correction"] = selection
            else:
                case = make_case(dimension, size, order, selection, 1/(64*size))
                if dimension == 2:
                    case["evidence"]["kind"] = "f9-spatial-v1"
            directory = target / f"{size}-{order}"
            path = directory.with_suffix(".json")
            path.write_bytes(canonical(case))
            for action in ("capture", "replay"):
                outcome, cost = run_visit(binary, path, directory, action, scope)
                if cost is None:
                    raise RuntimeError(f"{path} {action}: {outcome}")
                readouts[size][order, action] = cost
            trace = directory / "f9-trace.json"
            visit = first_visit(path, trace)
            if visit[0]["executable_sha256"] != binary_digest:
                raise ValueError(f"{path}: executable identity changed")
            if mapped:
                validate_geometry(case, {"run": visit[0]}, decoded)
            if order == "first-order":
                baseline = visit
                continue
            geometry = {"jacobian": 25/16, "time_scale": 5/4} if mapped else {}
            row = spatial_row(dimension, size, visit, baseline, **geometry)
            if selection == "blend-reconstruction":
                start = time.monotonic()
                check_weak_seed_trace(case,visit[0])
                row["weak_oracle_seconds"] = time.monotonic()-start
                row["report_bytes"] = trace.stat().st_size
                row["same_site_fraction"] = same_site_fraction(visit[1])
            rows.append(row | {"case_sha256": digest_path(path), "trace_sha256": digest_path(trace)})
    gates = resolved_slopes(rows, method)
    result = {"executable_sha256": binary_digest, "rows": rows, "gates": gates}
    (target / "spatial-result.json").write_bytes(canonical(result))
    if not (gates["active_met"] and gates["interior"]["met"] and gates["boundary"]["met"]
            and rows[-1].get("same_site_fraction", 1) > 0.9):
        raise ValueError(f"{chart} {method} {correction}: frozen spatial gate failed: {gates}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--install", type=Path, required=True)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--chart", choices=("line", "square", "oblique-rectangular", "oblique-sheared"), required=True)
    parser.add_argument("--method", choices=("muscl", "weno-js5"), required=True)
    parser.add_argument("--correction", choices=("epo", "blend-reconstruction"), required=True)
    parser.add_argument("--user-scope", action="store_true", help="use a user systemd instance for local replay")
    args = parser.parse_args()
    check_spatial(args.install.resolve(), args.evidence.resolve(), args.chart, args.method,
                  args.correction, args.user_scope)
