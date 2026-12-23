"""Run and independently inspect the bounded-stage F9 cases from an isolated install."""

import argparse
import copy
import hashlib
import json
import math
import shutil
import struct
import subprocess
from fractions import Fraction
from functools import partial
from pathlib import Path
from time import monotonic

from f9_executed_keys import executed_keys


ROOT = Path(__file__).resolve().parents[1]
ROWS = ((1, "f9-physical-graded-line"), (2, "f9-physical-graded-sheared"),
        (1, "f9-periodic-line"), (2, "f9-periodic-affine"), (2, "f9-indexed-copy-owner"))
SPATIAL_FIXTURE = "f9-spatial-smooth-square"
F8_SELECTOR_ROWS = ((1, "mobile-shock-1d"), (2, "channel-2d-ssprk3"))
MEAN_BUDGET_FIXTURES = {
    "17623880996": "f9-mean-budget-epo-uniform",
    "17622004256": "f9-mean-budget-epo-graded",
    "17624343179": "f9-mean-budget-blend-greedy",
    "17626201795": "f9-mean-budget-blend-endpoints",
}
TOL = 2 ** -40


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def digest_path(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def decoded(word):
    return struct.unpack(">d", int(word).to_bytes(8, "big"))[0]


def state(words):
    return list(map(decoded, words))


def close(observed, expected, message):
    if not math.isfinite(observed) or abs(observed - expected) > TOL * max(1, abs(observed), abs(expected)):
        raise ValueError(f"{message}: {observed!r} differs from {expected!r}")


def physical(u, area, gamma):
    rho, mx, my, energy = u
    pressure = (gamma - 1) * (energy - (mx * mx + my * my) / (2 * rho))
    vn = (mx * area[0] + my * area[1]) / rho
    return (rho * vn, mx * vn + pressure * area[0], my * vn + pressure * area[1], (energy + pressure) * vn)


def check_samples(stage, means):
    for i, receipt in enumerate(stage["sample_observations"]):
        assert receipt["cell"] == i
        groups = list(stage["column_samples"][i])
        if stage["row_samples"]:
            groups.extend(stage["row_samples"][i])
        points = []
        for group in groups:
            points.append(state(group["left_words"]))
            if group["middle_words"] is not None:
                points.append(state(group["middle_words"]))
            points.append(state(group["right_words"]))
        weights = list(map(Fraction, receipt["sample_weights"]))
        assert sum(weights) == 1 and all(weight > 0 for weight in weights)
        decoded_states = [list(map(Fraction, point)) for point in points]
        columns = zip(*decoded_states, strict=True)
        for actual, component, mean in zip(receipt["mean_residual"], columns, means[i], strict=True):
            expected = sum(w * v for w, v in zip(weights, component, strict=True)) - Fraction(mean)
            assert Fraction(actual) == expected
        for key in ("mean_entropy", "sample_entropy", "jensen_deficit"):
            lower, upper = [Fraction(receipt[key][bound]) for bound in ("lower", "upper")]
            assert lower <= upper
    assert len(stage["sample_observations"]) == len(means)


MEAN_BUDGET_REFUSAL_KIND = "f9-mean-budget-refusal-evidence-v1"
RECONSTRUCTION_BUDGET_REFUSAL_KIND = "f9-reconstruction-budget-refusal-evidence-v1"
RECONSTRUCTION_BUDGET_PINS = ROOT / "specifications/fixtures/f09/reconstruction-budget-refusal-pins.json"


def reconstruction_budget_cases():
    payload = RECONSTRUCTION_BUDGET_PINS.read_bytes()
    if hashlib.sha256(payload).hexdigest() != "4f36abe4916887bc9820b650844a4c20c2c85ee31085b8ecf7e3ffe12e603558":
        raise ValueError("the reconstruction budget case pins differ from the frozen proposal")
    pins = json.loads(payload)
    names = {}
    for digest, pin in pins.items():
        profile = "compact" if pin["profile"] == "f9-stage-compact-v1" else "stage"
        role = pin["role"].split("-")[0]
        names[f"f9-reconstruction-budget-{pin['producer']}-{profile}-{role}"] = (digest, pin)
    if len(names) != 12:
        raise ValueError("the reconstruction budget fixtures require twelve distinct bindings")
    return names


REFUSAL_KINDS = frozenset({
    "f9-refusal-evidence-v1", MEAN_BUDGET_REFUSAL_KIND, RECONSTRUCTION_BUDGET_REFUSAL_KIND,
})


def require_trajectory(report):
    if report.get("kind") in REFUSAL_KINDS:
        raise ValueError("refusal evidence cannot supply selector credit")
    return report


def inspect(report, case, case_file, binary):
    result = require_trajectory(report)["run"]
    assert report["trace_sha256"] == hashlib.sha256(canonical(result)).hexdigest()
    assert result["case_sha256"] == digest_path(case_file)
    assert result["executable_sha256"] == digest_path(binary)
    assert result["reconstruction"] == case["scheme"]["reconstruction"]
    assert result["correction"] == "none"
    assert result["mesh_sha256"] == hashlib.sha256(canonical(result["mesh"])).hexdigest()
    volume = list(map(decoded, result["mesh"]["volumes"]))
    gamma = case["model"]["gamma"]
    boundary = case.get("boundary_condition", {}).get("kind", "periodic")
    assert result["speed"] == case["scheme"].get("rusanov_speed", "legacy-endpoints")
    if "exact_solution" in case:
        ref = result["sampled_reference"]
        assert ref["time_word"] == result["t_final_word"]
        assert len(ref["state_words"]) == len(volume)
    max_advance_defect = 0.0
    nonconstant_trace = False
    direct = set()
    time = 0.0
    for step in result["steps"]:
        dt = decoded(step["dt_word"])
        assert decoded(step["time_word"]) == time
        expected_times = {0: time, 1: time + dt, 3: time + dt / 2}
        stage_labels = []
        for stage in step["stages"]:
            if stage["kind"] == "blend":
                continue
            stage_labels.append(stage["label"])
            assert decoded(stage["time_word"]) == expected_times[stage["label"]]
            input_states = [state(words) for words in stage["input_words"]]
            check_samples(stage, input_states)
            residual = [[0.0] * 4 for _ in volume]
            if boundary == "periodic":
                assert not stage["boundary"]
            for kind in ("interior", "boundary"):
                for entry in stage[kind]:
                    owner = entry["owner"]["cell"]
                    transfer = state(entry["transfer_words"])
                    integrated = [0.0] * 4
                    area = state(entry["area_words"])
                    for i, node in enumerate(entry["nodes"]):
                        assert node["index"] == i
                        if kind == "interior":
                            at_node = state(node["left_words"])
                            realized = state(node["transfer_words"])
                            right = state(node["right_words"])
                            rate = decoded(node["coefficient_word"])
                            for k, (fl, fr) in enumerate(zip(physical(at_node, area, gamma),
                                                             physical(right, area, gamma), strict=True)):
                                close(realized[k], (fl + fr - rate * (right[k] - at_node[k])) / 2,
                                      "interior Rusanov transfer")
                        else:
                            at_node = state(node["owner_words"])
                            details = node["realized"]
                            realized = state(details["transfer_words"])
                            branch = details["branch"]
                            if boundary == "copy-owner":
                                assert branch == "copy-owner" and entry["patch"] == "copy-owner"
                                assert node["selection"] is not None and not details["samples"]
                                assert decoded(details["coefficient_word"]) > 0
                                for observed, expected in zip(realized, physical(at_node, area, gamma), strict=True):
                                    close(observed, expected, "copy-owner Rusanov transfer")
                            if branch == "slip-wall-pressure":
                                direct.add(branch)
                                assert node["selection"] is None
                                rho, mx, my, energy = at_node
                                pressure = (gamma - 1) * (energy - (mx * mx + my * my) / (2 * rho))
                                assert realized[0] == realized[3] == 0
                                close(realized[1], pressure * area[0], "pressure force x")
                                close(realized[2], pressure * area[1], "pressure force y")
                        nonconstant_trace |= at_node != input_states[owner]
                        weight = decoded(node["weight_word"])
                        for j in range(4):
                            integrated[j] += weight * realized[j]
                    for j, observed in enumerate(transfer):
                        close(observed, integrated[j], "integrated face transfer")
                        residual[owner][j] += observed
                        if kind == "interior":
                            residual[entry["neighbor"]][j] -= observed
            for i, words in enumerate(stage["output_words"]):
                for observed, before, flow in zip(state(words), input_states[i], residual[i], strict=True):
                    expected = before - (dt / volume[i]) * flow
                    close(observed, expected, "forward update")
                    max_advance_defect = max(max_advance_defect, abs(observed - expected))
            assert "mean_entropy_ledger" in stage
        expected_labels = {"fe": [0], "ssprk2": [0, 1], "ssprk3": [0, 1, 3]}
        assert stage_labels == expected_labels[case["time"]["integrator"]]
        time += dt
        assert decoded(step["next_time_word"]) == time
    assert nonconstant_trace
    if boundary == "euler-physical-v2":
        assert "slip-wall-pressure" in direct
    return {"time": time, "max_independent_advance_defect": max_advance_defect}


def invoke(binary, directory, case, *args, status=0, deadline=None, return_exit=False, capture_refusal=None):
    remaining = 600 if deadline is None else deadline - monotonic()
    if remaining <= 0:
        raise TimeoutError(f"{case.name}: the installed case exceeded its 600-second budget")
    completed = subprocess.run(
        [str(binary), "--case", str(case), *map(str, args)],
        cwd=directory, text=True, capture_output=True, timeout=remaining, check=False,
    )
    if completed.returncode != status:
        failure = ValueError(f"{case.name}: exit {completed.returncode}: {completed.stdout}{completed.stderr}")
        if capture_refusal is not None:
            try:
                capture_refusal(completed.returncode, completed.stdout)
            except Exception as error:
                raise failure from error
        raise failure
    payload = json.loads(completed.stdout)
    return (completed.returncode, payload) if return_exit else payload


CAUSAL_CASES_PIN = ROOT/"specifications/fixtures/f09/causal-cases.sha256"


def causal_case_pins():
    pins = {}
    for row in CAUSAL_CASES_PIN.read_text().splitlines():
        sha,name = row.split()
        name = Path(name)
        assert name.parent == Path("cases/f9") and name.name.startswith("f9-causal-")
        assert name.stem not in pins and digest_path(ROOT/name)==sha
        pins[name.stem] = sha
    assert len(pins)==16
    return pins


def stage(destination, binaries):
    from check_f8_installed import ROWS as F8_ROWS, case as f8_case
    from check_f9_affine_open import stage_cases as stage_affine_open_cases
    from check_f9_blend import stage_cases as stage_blend_cases
    from check_f9_blend_grading import stage_cases as stage_blend_grading_cases
    from check_f9_blend_regimes import stage_cases as stage_blend_regime_cases
    from check_f9_high_open import stage_cases as stage_high_open_cases
    from check_f9_boundary_routes import stage_cases as stage_boundary_cases
    from check_f9_compact import stage_cases as stage_compact_cases
    from check_f9_epo import EPO_CASES, stage_cases
    from check_f9_muscl_closure import stage_cases as stage_closure_cases
    from check_f9_periodic_first_order import stage_cases as stage_periodic_first_order_cases
    from check_f9_periodic_reconstruction import stage_cases as stage_periodic_reconstruction_cases
    from check_f9_reconstruction_blend import stage_cases as stage_reconstruction_blend_cases
    from check_f9_polygons import stage_controls as stage_polygon_controls
    from check_f9_schedule_routes import stage_cases as stage_clock_cases
    from check_f9_speed_routes import stage_cases as stage_speed_cases
    from f9_discontinuity_campaign import stage_cases as stage_discontinuity_cases

    cases = destination / "share" / "cfdlean" / "f9"
    cases.mkdir(parents=True, exist_ok=True)
    for dimension in sorted({dimension for dimension, _ in ROWS}):
        binary = destination / "bin" / f"fv{dimension}d"
        binary.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(binaries / binary.name, binary)
    fixtures = {path.stem: path for path in (ROOT / "cases" / "f9").glob("*.json")}
    expected = {key for _, key in ROWS} | {key for _, key, parent in EPO_CASES if parent is None} | {SPATIAL_FIXTURE}
    expected.update(causal_case_pins())
    expected.update(MEAN_BUDGET_FIXTURES.values())
    expected.update(reconstruction_budget_cases())
    if set(fixtures) != expected:
        raise ValueError(f"F9 fixture coverage: missing {expected - fixtures.keys()}, extra {fixtures.keys() - expected}")
    for path in fixtures.values():
        shutil.copy2(path, cases)
    stage_cases(cases)
    stage_blend_cases(cases)
    stage_affine_open_cases(cases)
    stage_boundary_cases(cases)
    stage_polygon_controls(cases)
    stage_closure_cases(cases)
    stage_periodic_first_order_cases(cases)
    stage_periodic_reconstruction_cases(cases)
    stage_reconstruction_blend_cases(cases)
    stage_blend_grading_cases(cases)
    stage_blend_regime_cases(cases)
    stage_high_open_cases(cases)
    stage_clock_cases(cases)
    stage_speed_cases(cases)
    stage_compact_cases(cases)
    stage_discontinuity_cases(cases)
    for _, key in F8_SELECTOR_ROWS:
        config = f8_case(F8_ROWS[key])
        config["evidence"] = "certified"
        (cases / f"{key}.json").write_bytes(canonical(config))


def check_f8_selectors(install, target):
    for dimension, key in F8_SELECTOR_ROWS:
        case = install / "share" / "cfdlean" / "f9" / f"{key}.json"
        binary = install / "bin" / f"fv{dimension}d"
        work = target / key
        work.mkdir(parents=True)
        out = work / "run"
        run = partial(invoke, binary, work, deadline=monotonic() + 600)
        assert run(case, "--output", out)["status"] == "complete"
        assert (out / "f8-trace.json").is_file()
        assert run(case, "--f8-verify", out)["status"] == "verified"


def check_install(install, target, *, core_only=False):
    from check_f9_affine_open import check_install as check_affine_open
    from check_f9_blend import check_install as check_blend
    from check_f9_blend_grading import check_install as check_blend_grading
    from check_f9_blend_regimes import check_install as check_blend_regimes
    from check_f9_high_open import check_install as check_high_open
    from check_f9_boundary_routes import check_install as check_boundaries, check_refused_selectors
    from check_f9_boundary_routes import check_legacy_shapes
    from check_f9_compact import check_install as check_compact
    from check_f9_batch_controls import check_install as check_batch_controls
    from check_f9_epo import check_install as check_epo
    from check_f9_muscl_closure import check_install as check_closure
    from check_f9_periodic_first_order import check_install as check_periodic_first_order
    from check_f9_reconstruction_blend import check_installed as check_reconstruction_blend
    from check_f9_reconstruction_blend import check_located_refusals, check_mixed_gauss
    from check_f9_periodic_reconstruction import check_line_providers
    from check_f9_periodic_first_order import matrix_rows
    from check_f9_schedule_routes import check_install as check_clocks
    from check_f9_speed_routes import check_install as check_speeds
    from check_f9_polygons import GEOMETRY_SUITE, check_install as check_polygons

    check_line_providers(install, target/"periodic-line-providers")
    check_reconstruction_blend(install, target/"reconstruction-blend")
    check_located_refusals(install,target/"reconstruction-blend"/"located-refusals")
    check_mixed_gauss(install,target/"reconstruction-blend"/"mixed-gauss")
    check_blend_grading(install,target/"reconstruction-blend"/"grading")
    check_blend_regimes(install,target/"reconstruction-blend"/"regimes")
    check_high_open(install,target/"reconstruction-blend"/"high-only-open")
    check_affine_open(install, target/"affine-open")
    check_f8_selectors(install, target)
    check_epo(install, target)
    check_blend(install, target)
    check_boundaries(install, target)
    check_legacy_shapes(install, target / "legacy-shapes")
    check_refused_selectors(install, target / "selector-refusals")
    check_closure(install, target)
    check_clocks(install, target)
    check_speeds(install, target)
    check_periodic_first_order(install, target, matrix_rows("core") if core_only else None)
    for dimension, key in ROWS:
        case = install / "share" / "cfdlean" / "f9" / f"{key}.json"
        binary = install / "bin" / f"fv{dimension}d"
        work = target / key
        work.mkdir(parents=True, exist_ok=False)
        good = work / "run"
        config = json.loads(case.read_bytes())
        start = monotonic()
        run = partial(invoke, binary, work, deadline=start + 600)
        assert run(case, "--output", good)["status"] == "complete"
        trace = good / "f9-trace.json"
        if key in {ROWS[0][1], ROWS[1][1]}:
            original = digest_path(trace)
            sidecar = work / "successful-run-refusal.json"
            assert run(case, "--output", good, "--f9-refusal-evidence", sidecar)["status"] == "complete"
            assert digest_path(trace) == original and not sidecar.exists()
        report = json.loads(trace.read_bytes())
        receipt = inspect(report, config, case, binary)
        assert run(case, "--f9-verify", good)["status"] == "verified"
        assert run(case, "--f9-verify", good, "--dump-case", status=2)["reason"] == "incompatible-options"

        invalid = work / "invalid-selector.json"
        invalid_config = copy.deepcopy(config)
        invalid_config["evidence"] = {"kind": "invalid"}
        invalid.write_bytes(canonical(invalid_config))
        assert "evidence.kind" in run(invalid, "--output", work / "invalid", status=2)["reason"]
        invalid_config.pop("evidence")
        invalid_config["scheme"]["correction"] = None
        invalid.write_bytes(canonical(invalid_config))
        physical = config.get("boundary_condition", {}).get("kind") == "euler-physical-v2"
        expected = "f9-stage-evidence-required" if physical else "scheme.correction"
        assert expected in run(invalid, "--output", work / "invalid", status=2)["reason"]

        broken = copy.deepcopy(report)
        broken["run"]["executable_sha256"] = "0" * 64
        broken["trace_sha256"] = hashlib.sha256(canonical(broken["run"])).hexdigest()
        trace.write_bytes(canonical(broken))
        assert run(case, "--f9-verify", good, status=2)["reason"] == "executable-mismatch"

        broken = copy.deepcopy(report)
        visit = broken["run"]["steps"][0]["stages"][0]
        if not physical:
            entry, component = next((face, k) for face in visit["interior"]
                                    for k, word in enumerate(face["transfer_words"]) if decoded(word) != 0)
        else:
            entry = next(entry for entry in visit["boundary"]
                         if entry["nodes"][0]["realized"]["branch"] == "slip-wall-pressure")
            component = max((1, 2), key=lambda k: abs(decoded(entry["transfer_words"][k])))
            assert decoded(entry["transfer_words"][component]) != 0
        entry["transfer_words"][component] = "0"
        broken["trace_sha256"] = hashlib.sha256(canonical(broken["run"])).hexdigest()
        trace.write_bytes(canonical(broken))
        assert run(case, "--f9-verify", good, status=2)["reason"] == "f9-stage-ledger-mismatch"
        altered_sample = copy.deepcopy(report)
        group = altered_sample["run"]["steps"][0]["stages"][0]["column_samples"][0][0]
        if group["middle_words"] is not None:
            word = int(group["middle_words"][0])
            group["middle_words"][0] = str(word ^ 1)
            altered_sample["trace_sha256"] = hashlib.sha256(canonical(altered_sample["run"])).hexdigest()
            trace.write_bytes(canonical(altered_sample))
            assert run(case, "--f9-verify", good, status=2)["reason"] == "f9-stage-ledger-mismatch"
        trace.write_bytes(canonical(report))

        if physical:
            invalid = work / "missing-evidence.json"
            missing = {k: v for k, v in config.items() if k != "evidence"}
            invalid.write_bytes(canonical(missing))
            assert run(invalid, "--output", work / "missing", status=2)["reason"] == "f9-stage-evidence-required"

            legacy = copy.deepcopy(config)
            legacy["scheme"] = {"reconstruction": "first-order", "flux": "rusanov"}
            legacy["boundary_condition"]["kind"] = "euler-physical-v1"
            legacy["mesh"].pop("grading", None)
            legacy["evidence"] = "empirical"
            legacy["time"]["integrator"] = "ssprk3"
            legacy_file = work / "historical.json"
            legacy_file.write_bytes(canonical(legacy))
            assert run(legacy_file, "--output", work / "historical")["status"] == "complete"
            assert (work / "historical" / "f8-trace.json").is_file()
            legacy["evidence"] = {"kind": "f9-stage-v1"}
            legacy_file.write_bytes(canonical(legacy))
            assert run(legacy_file, "--output", work / "v1-f9", status=2)["reason"] == "f9-physical-schema"

        if dimension == 2 and physical:
            doubled = copy.deepcopy(config)
            doubled["mesh"]["faces"].append(doubled["mesh"]["faces"][0])
            invalid = work / "duplicate-face.json"
            invalid.write_bytes(canonical(doubled))
            rejected = run(invalid, "--output", work / "duplicate", status=2)
            assert rejected["reason"] == "duplicate-boundary-incidence"

        checked = ["realized-transfer", "stage-clock", "changed-trace-word"]
        if config["scheme"]["reconstruction"] == "weno-js5":
            checked.append("interior-sample")
        receipt.update({"wall_seconds": monotonic() - start, "checked_controls": checked,
                        "executed_selectors": executed_keys(config, report, decoded),
                        "trace_sha256": digest_path(trace), "case_sha256": digest_path(case),
                        "executable_sha256": digest_path(binary), "case": key})
        (work / "receipt.json").write_bytes(canonical(receipt) + b"\n")
        print(json.dumps(receipt))
    check_compact(install, target / "compact")
    check_batch_controls(install, target / "batch-controls")
    if not core_only:
        check_polygons(install, target / GEOMETRY_SUITE)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", type=Path)
    parser.add_argument("--binaries", type=Path, default=ROOT / ".lake/build/bin")
    parser.add_argument("--install", type=Path)
    parser.add_argument("--evidence", type=Path)
    from check_f9_periodic_reconstruction import GROUPS, SSPRK3_SHARDS
    from check_f9_periodic_reconstruction import check_install as check_periodic_reconstruction
    parser.add_argument("--group", choices=("all", "core", "physical", "triangular", "nonaffine", "mixed",
                                            *GROUPS, *SSPRK3_SHARDS), default="all")
    args = parser.parse_args()
    if args.stage:
        stage(args.stage.resolve(), args.binaries.resolve())
    elif args.install and args.evidence:
        if args.group in GROUPS or args.group in SSPRK3_SHARDS:
            check_periodic_reconstruction(args.install.resolve(), args.evidence.resolve(), args.group)
        elif args.group in {"all", "core"}:
            check_install(args.install.resolve(), args.evidence.resolve(), core_only=args.group == "core")
            if args.group == "all":
                for group in GROUPS:
                    check_periodic_reconstruction(args.install.resolve(), args.evidence.resolve(), group)
        else:
            from check_f9_periodic_first_order import check_install as check_first_order, matrix_rows
            check_first_order(args.install.resolve(), args.evidence.resolve(), matrix_rows(args.group))
            if args.group == "triangular":
                from check_f9_polygons import GEOMETRY_SUITE, check_install as check_polygons
                check_polygons(args.install.resolve(), args.evidence.resolve()/GEOMETRY_SUITE)
    else:
        parser.error("select either --stage or --install with --evidence")
