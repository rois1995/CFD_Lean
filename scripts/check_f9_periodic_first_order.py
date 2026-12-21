"""Exercise the installed first-order Euler geometry and boundary selectors."""

import hashlib
import json
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from functools import partial
from itertools import product
from pathlib import Path
from time import monotonic

from check_f8_installed import fields, indexed_mesh, patch, word
from check_f9_boundary_routes import REGIMES, case_for, check_transfers
from check_f9_compact import KIND, compact_name, digest, projected_steps
from check_f9_polygons import CYCLES, SHAPES, polygon_mesh
from check_f9_installed import canonical, decoded, digest_path, invoke
from check_f9_schedule_routes import LABELS, SCHEDULES, check_clocks
from check_f9_speed_routes import POLICIES, check_stage
from f9_executed_keys import executed_keys


GRADINGS = {
    "periodic-line": {"kind": "uniform"},
    "periodic-line-equal-widths": {"kind": "widths", "values": [1/8] * 8},
    "periodic-line-graded": {"kind": "widths", "values": [w/16 for w in (1, 2, 2, 3, 1, 2, 2, 3)]},
}
PLANAR = {"periodic-cartesian": (0, "rectangle", "x+y"),
          "periodic-sheared": (1/4, "sheared-quad", "x+3*y/4")}
INDEXED = {"indexed-copy-owner-rectangular": (0, "rectangle"),
           "indexed-copy-owner-sheared": (1/4, "sheared-quad")}
POLYGON_COPY_OWNER = {f"indexed-copy-owner-{key}": key for key in CYCLES}
POLYGON_PHYSICAL = {f"indexed-{key}": key for key in CYCLES}
ROWS = sorted(product(GRADINGS.keys() | PLANAR.keys() | INDEXED.keys() | POLYGON_COPY_OWNER.keys(),
                      POLICIES, LABELS, SCHEDULES))

PHYSICAL = {
    "bounded-1d": (1, "segment"),
    "bounded-1d-graded": (1, "segment"),
    "indexed-rectangular": (2, "rectangle"),
    "indexed-sheared": (2, "sheared-quad"),
    **{name: (2, SHAPES[shape]) for name, shape in POLYGON_PHYSICAL.items()},
}
PHYSICAL_ROWS = tuple(product(PHYSICAL, POLICIES, LABELS, SCHEDULES, (*REGIMES, "far-field")))


def physical_case(geometry, regime):
    dimension, _ = PHYSICAL[geometry]
    case = case_for(dimension, regime if regime != "far-field" else "subsonic", "epo", "first-order")
    if dimension == 1:
        case["mesh"]["cells"] = 4
        if geometry == "bounded-1d-graded":
            case["mesh"]["grading"] = {"kind": "widths", "values": [1/8, 3/8, 3/8, 1/8]}
    elif geometry in POLYGON_PHYSICAL:
        case["mesh"] = polygon_mesh(CYCLES[POLYGON_PHYSICAL[geometry]], physical=True)
    else:
        shear = 1/4 if geometry == "indexed-sheared" else 0
        case["mesh"] = indexed_mesh((2, 2), (("0", "1"), ("0", "1")), shear=shear)
    case["initial_condition"]["fields"]["p"] = "1+x/64"
    if regime == "far-field":
        velocity = [1/4] + [0]*(dimension-1)
        case["boundary_condition"]["patches"] = [
            patch(value["name"], "far-field", fields(1, 1, velocity))
            for value in case["boundary_condition"]["patches"]
        ]
    return case


def matrix_rows(group):
    polygon = POLYGON_COPY_OWNER | POLYGON_PHYSICAL
    if group == "core":
        return [row for row in ROWS if row[0] not in polygon]
    if group == "physical":
        return [row for row in PHYSICAL_ROWS if row[0] not in polygon]
    return [row for row in [*ROWS, *PHYSICAL_ROWS] if polygon.get(row[0]) == group]


def name_for(geometry, speed, integrator, schedule, regime=None):
    base = f"f9-first-order-{geometry}-{speed}-{integrator}-{schedule}"
    return f"{base}-{regime}" if regime is not None else base


def stage_cases(cases):
    line = (cases/"f9-periodic-line.json").read_bytes()
    plane = (cases/"f9-periodic-affine.json").read_bytes()
    indexed = (cases/"f9-indexed-copy-owner.json").read_bytes()
    templates = dict.fromkeys(GRADINGS, line) | dict.fromkeys(PLANAR, plane) | dict.fromkeys(INDEXED.keys() | POLYGON_COPY_OWNER.keys(), indexed)
    for geometry, speed, integrator, schedule in ROWS:
        case = json.loads(templates[geometry])
        case.pop("exact_solution", None)
        if geometry in GRADINGS:
            case["mesh"]["grading"] = GRADINGS[geometry]
            case["initial_condition"]["pressure"] = "1+cos(2*pi*x)/64"
        elif geometry in PLANAR:
            shear, _, phase = PLANAR[geometry]
            case["mesh"]["shear"] = shear
            case["initial_condition"]["density"] = f"1+sin(2*pi*({phase}))/16"
            case["initial_condition"]["pressure"] = f"1+cos(2*pi*({phase}))/64"
        elif geometry in POLYGON_COPY_OWNER:
            case["description"] = "First-order Euler on a checked polygonal copy-owner mesh."
            case["mesh"] = polygon_mesh(CYCLES[POLYGON_COPY_OWNER[geometry]], physical=False)
            case["initial_condition"]["fields"] = fields("1+x/32", "1+x/64", [1/8, 1/16])
        else:
            shear, _ = INDEXED[geometry]
            case["description"] = f"First-order Euler on the indexed {geometry.rsplit('-', 1)[-1]} copy-owner mesh."
            case["mesh"] = indexed_mesh((8, 8), (("0", "1"), ("0", "1")), shear=shear)
            for face in case["mesh"]["boundaries"]:
                del face["center"]
            case["initial_condition"]["fields"] = fields(
                "1+sin(2*pi*(x+y))/32", "1+cos(2*pi*(x+y))/64", [1/8, 1/16])
        stage_case(cases, case, geometry, speed, integrator, schedule)
    for geometry, speed, integrator, schedule, regime in PHYSICAL_ROWS:
        stage_case(cases, physical_case(geometry, regime), geometry, speed, integrator, schedule, regime)


def stage_case(cases, case, geometry, speed, integrator, schedule, regime=None):
    case["scheme"] = {"reconstruction": "first-order"}
    if speed != "legacy":
        case["scheme"]["rusanov_speed"] = speed
    case["time"] = SCHEDULES[schedule] | {"integrator": integrator, "cfl_max": 1/8}
    name = name_for(geometry, speed, integrator, schedule, regime)
    (cases/f"{name}.json").write_bytes(canonical(case))
    if geometry in POLYGON_COPY_OWNER or geometry in POLYGON_PHYSICAL:
        (cases/f"{compact_name(name)}.json").write_bytes(canonical(case | {"evidence": {"kind": KIND}}))


def check_install(install, target, rows=None):
    binaries = {d: install/"bin"/f"fv{d}d" for d in (1, 2)}
    executable_sha = {d: digest_path(path) for d, path in binaries.items()}
    root = Path(__file__).resolve().parents[1]
    baseline_path = root/"benchmarks/fv2d/f9-copy-owner-stage-parity.json"
    assert digest_path(baseline_path) == "0cb6f0c94621cc2a032784899e9c188146b1ca163f5e3f4e94907be8fae5e216"
    baseline = json.loads(baseline_path.read_bytes())
    assert baseline["cases"].keys() == {name_for(*row) for row in ROWS if row[0] in INDEXED}

    def check_case(row):
        geometry, speed, integrator, schedule, *physical = row
        regime = physical[0] if physical else None
        name = name_for(geometry, speed, integrator, schedule, regime)
        case_path = install/"share/cfdlean/f9"/f"{name}.json"
        case = json.loads(case_path.read_bytes())
        dimension = case["schema_version"]
        if geometry in POLYGON_COPY_OWNER:
            shape = SHAPES[POLYGON_COPY_OWNER[geometry]]
            branches = {"copy-owner"}
        elif regime is None:
            shape = "segment" if geometry in GRADINGS else (PLANAR | INDEXED)[geometry][1]
            branches = {"copy-owner" if geometry in INDEXED else "periodic"}
        else:
            _, shape = PHYSICAL[geometry]
            branches = {"far-field"} if regime == "far-field" else REGIMES[regime][1]
            if regime != "far-field" and dimension == 2:
                branches = branches | {"symmetry"}
        work = target/name
        work.mkdir(parents=True)
        run = partial(invoke, binaries[dimension], work, case_path, deadline=monotonic()+600)
        output = work/"run"
        capture = run("--output", output)
        replay = run("--f9-verify", output)
        assert capture["status"] == "complete" and replay["status"] == "verified"
        native = output/"f9-trace.json"
        original = native.read_bytes()
        trace = json.loads(original)
        body = trace["run"]
        if name in baseline["cases"]:
            old = baseline["cases"][name]
            assert old["case_sha256"] == digest_path(case_path)
            assert trace["trace_sha256"] == digest(body)
            assert digest(body | {"executable_sha256": baseline["executable_sha256"]}) == old["trace_sha256"]
        expected = [f"euler.{geometry}.{shape}.{branch}.rusanov.first-order.na.legacy.{speed}.{integrator}.{schedule}.f9-stage-v1"
                    for branch in sorted(branches)]
        keys = executed_keys(case, trace, decoded)
        assert keys == expected
        check_clocks(case, body, check_exterior=regime is None)
        for step in body["steps"]:
            for stage in step["stages"]:
                if stage["kind"] == "forward":
                    if regime is not None:
                        assert check_transfers(case, stage) == branches
                    check_stage(stage, body["mesh"], Fraction(case["model"]["gamma"]),
                                speed, case["time"]["cfl_max"], decoded(step["dt_word"]))
        body["steps"][0]["stages"][0]["time_word"] = word(1/8)
        original_sha = trace["trace_sha256"]
        trace["trace_sha256"] = hashlib.sha256(canonical(body)).hexdigest()
        try:
            native.write_bytes(canonical(trace))
            assert run("--f9-verify", output, status=2)["reason"] == "f9-stage-ledger-mismatch"
        finally:
            native.write_bytes(original)
        receipt = {"case": name, "case_sha256": digest_path(case_path), "executable_sha256": executable_sha[dimension],
                   "trace_sha256": original_sha, "executed_selectors": keys,
                   "checked_controls": ["realized-transfer", "stage-clock", "changed-trace-word"],
                   "capture": capture | {"exit": 0}, "replay": replay | {"exit": 0}}
        (work/"receipt.json").write_bytes(canonical(receipt))
        if geometry in POLYGON_COPY_OWNER or geometry in POLYGON_PHYSICAL:
            overlap = target/"compact"/name
            ordinary = overlap/"ordinary"
            ordinary.mkdir(parents=True)
            (ordinary/"f9-trace.json").hardlink_to(native)
            compact_case = case_path.with_name(f"{compact_name(name)}.json")
            compact_output = overlap/"compact"
            replay_compact = partial(invoke, binaries[dimension], work, compact_case, deadline=monotonic()+600)
            captured = replay_compact("--output", compact_output)
            verified = replay_compact("--f9-verify", compact_output)
            assert (captured["kind"], captured["status"]) == (KIND, "complete")
            assert (verified["kind"], verified["status"]) == (KIND, "verified")
            compact_trace = json.loads((compact_output/"f9-trace.json").read_bytes())
            restored = json.loads(original)
            assert restored["run"]["case_sha256"] == digest_path(case_path)
            assert restored["run"]["executable_sha256"] == executable_sha[dimension]
            projected = restored["run"] | {"steps": projected_steps(restored["run"]),
                                          "case_sha256": digest_path(compact_case)}
            assert compact_trace == restored | {"kind": KIND, "run": projected,
                                                 "trace_sha256": digest(projected)}
            (overlap/"receipt.json").write_bytes(canonical({
                "case": name, "executed_selectors": keys, "capture": captured | {"exit": 0},
                "replay": verified | {"exit": 0}, "compact_trace_sha256": compact_trace["trace_sha256"],
            }))

    pool = ThreadPoolExecutor(max_workers=2)
    try:
        for _ in pool.map(check_case, [*ROWS, *PHYSICAL_ROWS] if rows is None else rows):
            pass
    finally:
        pool.shutdown(cancel_futures=True)
