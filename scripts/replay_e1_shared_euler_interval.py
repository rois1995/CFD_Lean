"""Compare the compiled E1E binding with the legacy executables and frozen oracle."""

from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction
import hashlib
import importlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory

LEGACY = ".lake/build/bin/e1EulerIntervalReplay"
SHARED = ".lake/build/bin/e1SharedEulerIntervalReplay"
DRIVER = ".lake/build/bin/fv1d"
ORACLE = "benchmarks/ReviewCases/e1e_euler_oracle.py"
DRIVER_REPLAY = "benchmarks/ReviewCases/e1e_driver_replay.py"
DRIVER_BASELINE = "1cc3a42f38a24d7f77d655106a185441ac805ace"
BUILD = ["lake", "build", "--wfail", "e1EulerIntervalReplay", "e1SharedEulerIntervalReplay", "fv1d"]
COMMANDS = {"legacy": [LEGACY, "--measure"], "shared": [SHARED, "--measure"],
            "oracle": ["python3", ORACLE, "--measure"], "structured_replay": [SHARED, "{driver_trace}"],
            "driver_replay": ["python3", "scripts/replay_e1_shared_euler_interval.py",
                              "{candidate}", "{baseline}/FVMain.lean", "{lean}"]}
SCOPE = {"scope-burgers": "requires-euler-model", "scope-mesh": "requires-uniform-mesh",
         "scope-reconstruction": "requires-first-order-reconstruction", "scope-integrator": "requires-fe-or-ssprk3"}
SHORT = {"constant-fe", "constant-ssprk3", "alternating-fe", "singleton-fe", "singleton-ssprk3"}
WAVES = {f"wave-{method}-{n}-{k}" for method in ("fe", "ssprk3") for n, k in ((16, 8), (64, 16), (16, 24))}
REJECTIONS = [("invalidParameters", 1), ("invalidParameters", 1), ("wordBinding", 2),
              ("nonfinite", 2), ("resourceLimit", 0), ("invalidParameters", 0)]
PASSED = "E1E square-root, admissibility, exact trajectory and word-binding controls passed."
REASONS = {"invalid-parameters": "invalidParameters", "nonfinite": "nonfinite", "shape": "shape",
           "word-binding": "wordBinding", "width-budget": "widthBudget", "error-budget": "errorBudget",
           "resource-limit": "resourceLimit"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def output(command):
    return subprocess.check_output(command, text=True).strip()


def support():
    path = str(Path(__file__).resolve().parents[1] / "benchmarks/ReviewCases")
    sys.path.insert(0, path)
    try:
        return importlib.import_module("e1e_driver_replay"), importlib.import_module("e1e_euler_oracle")
    finally:
        sys.path.remove(path)


def observe_shared(text):
    traces, rejections = {}, []
    lines = text.splitlines()
    require(lines.count(PASSED) == 1, "shared Euler controls did not finish")
    for line in lines:
        if line == PASSED:
            continue
        row = json.loads(line)
        if "label" in row:
            label = row.pop("label")
            require(label not in traces, f"duplicate Euler trace {label}")
            traces[label] = row
        else:
            rejections.append((row["reason"], row["step"]))
    return {"traces": traces, "rejections": rejections}


def observe_legacy(text):
    waves = {}
    lines = text.splitlines()
    require(lines.count(PASSED) == 1, "legacy Euler controls did not finish")
    for line in lines:
        if line == PASSED:
            continue
        kind, method, *fields = line.split()
        row = dict(field.split("=", 1) for field in fields)
        label = f"wave-{method}-{row.pop('N')}-{row.pop('K')}"
        require(kind == "E1E-wave" and row.pop("p") == "80" and label not in waves,
                f"unexpected legacy qualification row {line}")
        waves[label] = row
    return waves


def decode_trace(driver, trace):
    dx, gamma, cfl, cfl_max = (driver.decode(trace[key]) for key in ("dx", "gamma", "cfl", "cflMax"))
    initial = driver.states(trace["initial"])
    dt = [driver.decode(step["dt"]) for step in trace["steps"]]
    words = [driver.states(step["output"]) for step in trace["steps"]]
    require(trace["count"] == len(dt) and 0 < cfl <= cfl_max, "Euler trace input shape or planner mismatch")
    return dx, gamma, cfl, cfl_max, initial, dt, words


def oracle_result(driver, oracle, trace):
    dx, gamma, _, _, initial, dt, words = decode_trace(driver, trace)
    require(Fraction(*trace["widthBudget"]) == oracle.WIDTH_BUDGET
            and Fraction(*trace["errorBudget"]) == oracle.ERROR_BUDGET, "Euler replay budgets differ")
    try:
        reports = oracle.certify(trace["method"], dx, dt, initial, words, gamma)
    except oracle.Rejected as exc:
        reason, step = exc.args
        return {"status": "rejected", "reason": REASONS[reason], "step": step}
    return {"status": "accepted", "summaries": [{"width": "0", "bound": "0"}] + [
        {"width": str(width), "bound": str(bound)} for _, width, bound in reports]}


def normalized_result(result):
    if result["status"] == "accepted":
        return {"status": "accepted", "summaries": [
            {"width": str(Fraction(r["width"])), "bound": str(Fraction(r["bound"]))} for r in result["summaries"]]}
    return result


def compare_native(driver, oracle, legacy, shared):
    traces = shared["traces"]
    require(set(traces) == SHORT | WAVES and set(legacy) == WAVES
            and list(map(tuple, shared["rejections"])) == REJECTIONS, "Euler native inventory differs")
    observations = {}
    for label, row in traces.items():
        trace = row["trace"]
        method = trace["method"]
        result = normalized_result(row["result"])
        expected = oracle_result(driver, oracle, trace)
        require(result == expected,
                f"Euler intervals differ from the oracle for {label}")
        observations[label] = expected
        dx, gamma, cfl, cfl_max, initial, steps, words = decode_trace(driver, trace)
        require([driver.words(oracle.flatten(v)) for v in words] ==
                [driver.words(oracle.flatten(v)) for v in oracle.native_trace(method, dx, steps, initial, gamma)],
                f"Euler native words differ from the oracle for {label}")
        if label in SHORT:
            require(label.endswith(method) and row["checker_ns"] is None and result["status"] == "accepted",
                    f"short Euler trace failed: {label}")
            continue
        _, expected_method, n, k = label.split("-")
        n, k = int(n), int(k)
        wanted_cfl = 0.5 if k == 24 else 0.01
        expected_initial, expected_dx, expected_dt, expected_gamma = oracle.fixture("wave", n, wanted_cfl)
        require(method == expected_method and len(initial) == n and len(steps) == k and cfl == wanted_cfl
                and cfl_max == 0.9 and (dx, gamma) == (expected_dx, expected_gamma)
                and driver.words(oracle.flatten(initial)) == driver.words(oracle.flatten(expected_initial))
                and driver.words(steps) == driver.words([expected_dt] * k), f"Euler qualification input drift: {label}")
        old = legacy[label]
        require(float(old["cfl"]) == wanted_cfl and old["outcome"] == expected["status"]
                and int(old["checker_ns"]) > 0 and len(row["checker_ns"]) == 2
                and all(isinstance(t, int) and t > 0 for t in row["checker_ns"]), f"Euler timing or verdict missing: {label}")
        if k == 24:
            prefix = 19 if method == "fe" else 11
            require(expected == {"status": "rejected", "reason": "widthBudget", "step": prefix}
                    and old["reason"] == "width-budget" and int(old["prefix"]) == prefix,
                    f"Euler qualification rejection differs: {label}")
        else:
            summaries = expected["summaries"]
            require(Fraction(old["first_width"]) == Fraction(summaries[1]["width"])
                    and Fraction(old["max_width"]) == max(Fraction(x["width"]) for x in summaries)
                    and Fraction(old["max_bound"]) == max(Fraction(x["bound"]) for x in summaries),
                    f"legacy Euler maxima differ: {label}")
    return observations


def driver_trace(driver, payload):
    fields = ("dx", "gamma", "cfl", "cfl_max")
    trace = dict(zip(("dx", "gamma", "cfl", "cflMax"), (int(payload[f"{k}_word"]) for k in fields), strict=True))
    return trace | {
        "method": driver.METHODS[payload["integrator"]], "initial": list(map(int, payload["initial_words"])),
        "count": payload["steps"], "widthBudget": list(Fraction(payload["width_budget"]).as_integer_ratio()),
        "errorBudget": list(Fraction(payload["error_budget"]).as_integer_ratio()),
        "steps": [{"dt": int(step["dt_word"]), "output": list(map(int, step["output_words"]))}
                  for step in payload["trace"]],
    }


def observe_driver(driver, root):
    cases = {}
    names = {path.stem for path in root.glob("e1e-*.json")} | SCOPE.keys()
    for name in sorted(names):
        manifest = json.loads((root / (name + "-run") / "run.json").read_bytes())
        payload = manifest[driver.KEY]
        status = payload["status"]
        case = {"driver": {"status": status, "reason": payload["reason"], "step": payload["failing_prefix"],
                           "maximum_width": payload["maximum_width"], "maximum_bound": payload["maximum_bound"]}}
        if status != "out-of-scope":
            trace = driver_trace(driver, payload)
            request = root / "driver-trace.json"
            request.write_text(json.dumps(trace))
            case.update(trace=trace, result=json.loads(output([SHARED, str(request)])))
        cases[name] = case
    return cases


def compare_driver(driver, oracle, cases):
    require(Counter(row["driver"]["status"] for row in cases.values()) ==
            {"accepted": 6, "rejected": 5, "out-of-scope": 4}, "Euler driver inventory differs")
    with TemporaryDirectory() as tmp:
        oracle.write_cases(Path(tmp))
        names = {path.stem for path in Path(tmp).glob("e1e-*.json")} | SCOPE.keys()
    require(set(cases) == names, "Euler driver fixture names differ")
    expected = {}
    for name, row in cases.items():
        observed = row["driver"]
        if name in SCOPE:
            require(observed == {"status": "out-of-scope", "reason": SCOPE[name], "step": None,
                                 "maximum_width": None, "maximum_bound": None} and set(row) == {"driver"},
                    f"Euler driver scope differs for {name}")
            continue
        result = normalized_result(row["result"])
        expected[name] = oracle_result(driver, oracle, row["trace"])
        require(result == expected[name] and observed["status"] == result["status"], f"Euler case differs: {name}")
        if result["status"] == "accepted":
            require(observed["reason"] is None and observed["step"] is None
                    and Fraction(observed["maximum_width"]) == max(Fraction(s["width"]) for s in result["summaries"])
                    and Fraction(observed["maximum_bound"]) == max(Fraction(s["bound"]) for s in result["summaries"]),
                    f"Euler driver maxima differ: {name}")
        else:
            require(observed["maximum_width"] is None and observed["maximum_bound"] is None
                    and REASONS[observed["reason"]] == result["reason"] and observed["step"] == result["step"],
                    f"Euler driver first rejection differs: {name}")
    return expected


def main(candidate, baseline, lean):
    driver, oracle = support()
    legacy = observe_legacy(output(COMMANDS["legacy"]))
    shared = observe_shared(output(COMMANDS["shared"]))
    subprocess.run(COMMANDS["oracle"], check=True, stdout=sys.stderr)
    native_oracle = compare_native(driver, oracle, legacy, shared)
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        with redirect_stdout(sys.stderr):
            driver.case_replay(Path(DRIVER).resolve(), candidate, root)
            driver.compare_baseline(Path(DRIVER).resolve(), candidate, Path(lean).absolute(),
                                    Path(baseline).resolve(), root)
        fixtures = observe_driver(driver, root)
    driver_oracle = compare_driver(driver, oracle, fixtures)

    manifest = json.loads(Path("lake-manifest.json").read_text())
    print(json.dumps({
        "candidate": candidate, "tested_tree": output(["git", "rev-parse", "HEAD^{tree}"]),
        "lean": output(["lean", "--version"]), "platform": f"{platform.system()} {platform.machine()}",
        "runner": {"image": os.environ.get("ImageOS"), "version": os.environ.get("ImageVersion")},
        "mathlib_revision": next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"),
        "lake_manifest_sha256": digest("lake-manifest.json"), "build_command": BUILD, "commands": COMMANDS,
        "driver_baseline": DRIVER_BASELINE,
        "executable_sha256": {name: digest(path) for name, path in (("legacy", LEGACY), ("shared", SHARED), ("driver", DRIVER))},
        "exit_status": 0, "legacy": legacy, "shared": shared, "oracle": native_oracle, "driver_cases": fixtures,
        "driver_oracle": driver_oracle, "legacy_driver_comparison": "passed",
    }, indent=2))


if __name__ == "__main__":
    main(*sys.argv[1:])
