"""Check the installed one-stage F9 spatial profile against its byte and mesh limits."""

import argparse
import copy
import hashlib
import json
import subprocess
from pathlib import Path

from check_f8_installed import indexed_mesh
from check_f9_installed import SPATIAL_FIXTURE, canonical, require_trajectory
from f9_smooth_contact import make_case


STAGE_LIMIT = 67108865
STUDY_LIMIT = 402653184
CASE_LIMIT = 64 * 1024 * 1024


def write_case(target, name, config):
    path = target / f"{name}.json"
    path.write_bytes(canonical(config))
    return path


def invoke_cli(binary, target, args, *, status=0, reason=None, passes_size=False):
    command = [str(binary), *map(str, args)]
    result = subprocess.run(command, cwd=target, capture_output=True, text=True, timeout=3600, check=False)
    if result.returncode != status:
        raise ValueError(f"{command}: exit {result.returncode} {result.stdout}{result.stderr}")
    report = json.loads(result.stdout)
    if reason is not None:
        assert report["reason"] == reason, report
    if passes_size:
        assert report["reason"] != "report-limit", report
    return report


def invoke(binary, target, case, *args, **expect):
    return invoke_cli(binary, target, ("--case", case, *args), **expect)


def config_for(size, order, correction, spatial):
    value = make_case(2, size, order, correction, 1/(64*size))
    value["evidence"]["kind"] = "f9-spatial-v1" if spatial else "f9-stage-v1"
    return value


def displace_vertex(config):
    mesh = config["mesh"]
    n = 32
    original = [1/2, 1/2]
    moved = [1/2 + 1/128, 1/2]
    for cell in mesh["cells"]:
        vertices = cell["vertices"]
        if original not in vertices:
            continue
        vertices[vertices.index(original)] = moved
        cell["volume"] = sum(x*y_next - y*x_next for (x,y), (x_next,y_next) in
                             zip(vertices, vertices[1:] + vertices[:1], strict=True)) / 2
    update_areas(mesh, n)


def update_areas(mesh, n):
    def points(owner, side):
        vertices = mesh["cells"][owner]["vertices"]
        return vertices[side], vertices[(side + 1) % 4]

    for face in mesh["faces"]:
        owner, neighbor = face["owner"], face["neighbour"]
        side = 1 if neighbor == owner + 1 else 2
        if side == 2:
            assert neighbor == owner + n
        a, b = points(owner, side)
        face["area"] = [b[1] - a[1], a[0] - b[0]]
    for face in mesh["boundaries"]:
        dx, dy = face["area"]
        side = (1 if dx > 0 else 3) if dx else (2 if dy > 0 else 0)
        a, b = points(face["owner"], side)
        face["area"] = [b[1] - a[1], a[0] - b[0]]
        face["center"] = [(a[0]+b[0])/2, (a[1]+b[1])/2]


def check_install(install, target):
    binary = install / "bin/fv2d"
    line = install / "bin/fv1d"
    target.mkdir(parents=True, exist_ok=True)
    packaged_case = install / "share/cfdlean/f9" / (SPATIAL_FIXTURE + ".json")
    packaged_run = target / "packaged-smooth-square"
    assert invoke(binary, target, packaged_case, "--f9-spatial", "--output", packaged_run)["status"] == "complete"
    trace = packaged_run / "f9-trace.json"
    original = hashlib.sha256(trace.read_bytes()).hexdigest()
    sidecar = target / "successful-spatial-refusal.json"
    assert invoke(binary, target, packaged_case, "--f9-spatial", "--output", packaged_run,
                  "--f9-refusal-evidence", sidecar)["status"] == "complete"
    assert hashlib.sha256(trace.read_bytes()).hexdigest() == original and not sidecar.exists()
    assert invoke(binary, target, packaged_case, "--f9-verify", packaged_run)["status"] == "verified"
    for order, correction in (("first-order", None), ("muscl", "epo"), ("weno-js5", "epo")):
        variants = []
        for spatial in (False, True):
            profile = "study" if spatial else "stage"
            cfg = config_for(16, order, correction, spatial)
            name = f"overlap-{order}-{profile}"
            case = write_case(target, name, cfg)
            output = target / name
            flags = ("--f9-spatial",) if spatial else ()
            receipt = invoke(binary, target, case, *flags, "--output", output)
            assert receipt["status"] == "complete"
            assert receipt["kind"] == cfg["evidence"]["kind"]
            assert invoke(binary, target, case, "--f9-verify", output)["status"] == "verified"
            report = require_trajectory(json.loads((output / "f9-trace.json").read_bytes()))["run"]
            del report["case_sha256"]
            variants.append(report)
        assert variants[0] == variants[1], order

    stage_case = target / "overlap-first-order-stage.json"
    study_case = target / "overlap-first-order-study.json"
    stage_trace = target / "overlap-first-order-stage"
    study_trace = target / "overlap-first-order-study"
    bad_output = target / "incompatible"
    for arguments in (
        ("--f9-spatial", "--case", study_case, "--output", bad_output),
        ("--case", study_case, "--f9-spatial", "--output", bad_output, "--extra"),
        ("--case", study_case, "--f9-spatial"),
        ("--case", study_case, "--f9-spatial", "--f9-verify", study_trace),
        ("--case", study_case, "--f9-spatial", "--f8-verify", study_trace),
    ):
        refusal = invoke_cli(binary, target, arguments, status=2, reason="incompatible-options")
        assert refusal["kind"] == "f9-spatial-v1"
        assert not bad_output.exists()
    invoke(binary, target, stage_case, "--f9-spatial", "--output", bad_output, status=2, reason="f9-report-schema")
    ordinary = config_for(16, "first-order", None, False)
    del ordinary["evidence"]
    ordinary["boundary_condition"]["kind"] = "euler-physical-v1"
    case = write_case(target, "ordinary-case", ordinary)
    invoke(binary, target, case, "--f9-spatial", "--output", bad_output, status=2, reason="f9-case-required")
    invoke(binary, target, study_case, "--output", target / "ordinary", status=2,
           reason="f9-spatial-requires-command")
    invoke(line, target, study_case, "--f9-verify", study_trace, status=2,
           reason="f9-spatial-requires-indexed-plane")
    invoke(binary, target, study_case, "--f9-verify", stage_trace, status=2, reason="f9-report-schema")
    invoke(binary, target, stage_case, "--f9-verify", study_trace, status=2, reason="f9-report-schema")
    changed_case = target / "changed.json"
    changed_case.write_bytes(study_case.read_bytes() + b"\n")
    invoke(binary, target, changed_case, "--f9-verify", study_trace, status=2, reason="case-mismatch")

    trace = study_trace / "f9-trace.json"
    original = require_trajectory(json.loads(trace.read_bytes()))
    for name in ("identity", "transfer"):
        changed = copy.deepcopy(original)
        if name == "identity":
            changed["run"]["executable_sha256"] = "0"*64
            reason = "executable-mismatch"
        else:
            changed["run"]["steps"][0]["stages"][0]["interior"][0]["transfer_words"][0] = "0"
            reason = "f9-stage-ledger-mismatch"
        changed["trace_sha256"] = hashlib.sha256(canonical(changed["run"])).hexdigest()
        trace.write_bytes(canonical(changed))
        invoke(binary, target, study_case, "--f9-verify", study_trace, status=2, reason=reason)
    trace.write_bytes(canonical(original))

    for name, time in {
        "zero-steps": {"steps": 0},
        "ssprk3": {"integrator": "ssprk3"},
        "cfl-fixed": {"dt": None, "cfl": 1/8},
        "adaptive": {"dt": None, "steps": None, "policy": "adaptive", "final_time": 1/8, "cfl": 1/8},
    }.items():
        cfg = config_for(16, "first-order", None, True)
        cfg["time"].update(time)
        cfg["time"] = {key: value for key, value in cfg["time"].items() if value is not None}
        case = write_case(target, name, cfg)
        expected = None if name == "zero-steps" else "f9-spatial-requires-one-prescribed-fe"
        refusal = invoke(binary, target, case, "--f9-spatial", "--output", target / name,
                         status=2, reason=expected)
        if name == "zero-steps":
            assert "$.time.steps" in refusal["reason"]

    periodic = json.loads((install / "share/cfdlean/f9/f9-periodic-affine.json").read_bytes())
    periodic["evidence"]["kind"] = "f9-spatial-v1"
    case = write_case(target, "periodic-study", periodic)
    invoke(binary, target, case, "--f9-spatial", "--output", target / "periodic-study", status=2,
           reason="f9-spatial-requires-indexed-plane")
    for kind in ("f9-stage-v1", "f9-spatial-v1"):
        cfg = config_for(32, "first-order", None, kind == "f9-spatial-v1")
        cfg["mesh"]["faces"].append(cfg["mesh"]["faces"][0])
        case = write_case(target, f"duplicate-{kind}", cfg)
        if kind == "f9-stage-v1":
            invoke(binary, target, case, "--output", target / "oversized-stage",
                   status=2, reason="physical-mesh-scope")
        else:
            invoke(binary, target, case, "--f9-spatial", "--output", target / "duplicate-study",
                   status=2, reason="duplicate-boundary-incidence")

    nonaffine = config_for(32, "first-order", None, True)
    displace_vertex(nonaffine)
    case = write_case(target, "nonaffine", nonaffine)
    invoke(binary, target, case, "--f9-spatial", "--output", target / "nonaffine",
           status=2, reason="invalid-boundary-cell")
    piecewise = config_for(32, "first-order", None, True)
    for cell in piecewise["mesh"]["cells"]:
        for vertex in cell["vertices"]:
            vertex[0] += max(0, (vertex[1] - 1/2) / 4)
    update_areas(piecewise["mesh"], 32)
    case = write_case(target, "piecewise-affine", piecewise)
    invoke(binary, target, case, "--f9-spatial", "--output", target / "piecewise-affine",
           status=2, reason="f9-spatial-chart-required")

    old_physical = config_for(32, "first-order", None, False)
    old_physical["evidence"] = "empirical"
    old_physical["boundary_condition"]["kind"] = "euler-physical-v1"
    case = write_case(target, "oversized-physical", old_physical)
    invoke(binary, target, case, "--output", target / "oversized-physical",
           status=2, reason="physical-mesh-scope")

    excessive_cells = config_for(16, "first-order", None, True)
    excessive_cells["mesh"]["cells"] = excessive_cells["mesh"]["cells"][:1] * 16385
    case = write_case(target, "volume-limit", excessive_cells)
    invoke(binary, target, case, "--f9-spatial", "--output", target / "volume-limit",
           status=4, reason="physical-mesh-scope")
    too_wide = config_for(16, "first-order", None, True)
    too_wide["mesh"] = indexed_mesh((129, 127), (("0", "129/128"), ("0", "127/128")))
    case = write_case(target, "axis-limit", too_wide)
    invoke(binary, target, case, "--f9-spatial", "--output", target / "axis-limit",
           status=4, reason="f9-spatial-chart-scope")

    bytes_case = target / "case-limit.json"
    with bytes_case.open("wb") as stream:
        stream.truncate(CASE_LIMIT + 1)
    invoke(binary, target, bytes_case, "--f9-spatial", "--output", target / "case-limit",
           status=4, reason="report-limit")
    bytes_case.unlink()
    for profile, case, bound in (("stage", stage_case, STAGE_LIMIT), ("study", study_case, STUDY_LIMIT)):
        directory = target / f"report-byte-{profile}"
        directory.mkdir()
        path = directory / "f9-trace.json"
        with path.open("wb") as stream:
            stream.truncate(bound)
        invoke(binary, target, case, "--f9-verify", directory, status=2, passes_size=True)
        with path.open("ab") as stream:
            stream.write(b"\0")
        invoke(binary, target, case, "--f9-verify", directory, status=4, reason="report-limit")
        path.unlink()

    traces = {}
    for path in sorted(target.glob("*/f9-trace.json")):
        with path.open("rb") as stream:
            traces[str(path.relative_to(target))] = hashlib.file_digest(stream, "sha256").hexdigest()
    receipt = {"status": "verified", "kind": "f9-spatial-control-v1", "traces": traces,
               "executables": {path.name: hashlib.sha256(path.read_bytes()).hexdigest() for path in (line, binary)}}
    (target / "receipt.json").write_bytes(canonical(receipt))
    print(json.dumps(receipt, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--install", type=Path, required=True)
    parser.add_argument("--evidence", type=Path, required=True)
    args = parser.parse_args()
    check_install(args.install.resolve(), args.evidence.resolve())
