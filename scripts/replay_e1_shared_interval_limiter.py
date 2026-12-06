"""Archive native, oracle and case-only driver controls for U3 E1I-M."""

from contextlib import redirect_stdout
from fractions import Fraction
import hashlib
import importlib
import json
from pathlib import Path
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory

LEGACY = ".lake/build/bin/e1IntervalLimiterReplay"
SHARED = ".lake/build/bin/e1SharedIntervalLimiterReplay"
DRIVER = ".lake/build/bin/fv1d"
ORACLE = "benchmarks/ReviewCases/e1im_muscl_oracle.py"
DRIVER_REPLAY = "benchmarks/ReviewCases/e1im_driver_replay.py"
DRIVER_BASELINE = "f380a64a615e035c7b071a01c9c461ffe8253057"
BUILD = ["lake", "build", "--wfail", "e1IntervalLimiterReplay", "e1SharedIntervalLimiterReplay", "fv1d"]
COMMANDS = {"legacy": [LEGACY], "shared": [SHARED], "oracle": ["python3", ORACLE],
            "driver_replay": ["python3", "scripts/replay_e1_shared_interval_limiter.py",
                              "{candidate}", "{baseline}/FVMain.lean", "{lean}"],
            "structured_replay": [SHARED, "{driver_trace}"]}


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def output(command):
    return subprocess.check_output(command, text=True).strip()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def fraction(value):
    q = Fraction(value)
    return f"{q.numerator}/{q.denominator}"


def driver_support():
    path = str(Path(__file__).resolve().parents[1] / "benchmarks/ReviewCases")
    sys.path.insert(0, path)
    try:
        return importlib.import_module("e1im_driver_replay")
    finally:
        sys.path.remove(path)


def observe_native(text):
    traces = []
    rejected = []
    zero_width = False
    for line in text.splitlines():
        if line.startswith("{"):
            row = json.loads(line)
            row["words"] = [[f"{int(word):016x}" for word in step] for step in row["words"]]
            traces.append(row)
        elif line.startswith("rejection "):
            parts = dict(field.split("=", 1) for field in line.split()[1:])
            rejected.append([parts["reason"].rsplit(".", 1)[-1], int(parts["step"])])
        elif line == "audited zero width reports undefined division":
            zero_width = True
        else:
            require(line == "E1I-M compiled trajectory controls passed", f"unexpected native replay line: {line}")
    return {"traces": traces, "rejections": rejected, "zero_width_failure": zero_width}


def oracle_summary(reports):
    return [{"width": "0/1", "bound": "0/1"}] + [
        {"width": fraction(width), "bound": fraction(bound)} for _, width, bound in reports
    ]


def oracle_observation(pinned):
    rows = []
    for limiter in pinned.LIMITERS:
        for method in pinned.METHODS:
            times = [0.0625, 0.03125]
            outputs = pinned.native_trace(limiter, method, 3, times, pinned.ROUNDED_STATE)
            reports = pinned.enclosure(limiter, method, 3, times, pinned.ROUNDED_STATE, outputs)
            rows.append({"limiter": limiter, "method": method,
                         "words": [list(pinned.words(step)) for step in outputs],
                         "summaries": oracle_summary(reports)})
    return rows


def compare_observations(legacy, shared, oracle):
    require(shared["traces"] == oracle and len(oracle) == 18,
            "compiled limiter interval observations differ from the independent oracle")
    require([{k: v for k, v in row.items() if k != "summaries"} for row in shared["traces"]] == legacy["traces"],
            "compiled limiter interval words differ from the legacy replay")


def read_driver_cases(pinned, root):
    cases = {}
    for filename, _ in pinned.fixtures():
        manifest = json.loads((root / (Path(filename).stem + "-run") / "run.json").read_bytes())
        payload = manifest[pinned.KEY]
        status = payload["status"]
        case = {
            "driver": {"status": status, "reason": payload["reason"], "step": payload["failing_prefix"],
                       "maximum_width": (fraction(payload["maximum_width"]) if status == "accepted" else None),
                       "maximum_bound": (fraction(payload["maximum_bound"]) if status == "accepted" else None)},
            "replayed": status != "out-of-scope",
        }
        if case["replayed"]:
            width_words = payload["width_words"]
            require(len(width_words) == len(payload["initial_words"]) and len(set(width_words)) == 1,
                    f"recorded E1I-M widths are inconsistent: {filename}")
            case["trace"] = {
                "limiter": pinned.NAMES[payload["limiter"]],
                "method": pinned.MANIFEST_METHODS[payload["integrator"]],
                "dx": int(width_words[0]), "initial": list(map(int, payload["initial_words"])),
                "count": payload["steps"],
                "widthBudget": Fraction(payload["width_budget"]).as_integer_ratio(),
                "errorBudget": Fraction(payload["error_budget"]).as_integer_ratio(),
                "steps": [{"dt": int(step["dt_word"]), "output": list(map(int, step["output_words"]))}
                          for step in payload["trace"]],
            }
            request_path = root / "driver-trace.json"
            request_path.write_text(json.dumps(case["trace"]))
            case["shared"] = json.loads(output([SHARED, str(request_path)]))
        cases[filename] = case
    return cases


def compare_driver_cases(pinned, cases):
    require(set(cases) == {name for name, _ in pinned.fixtures()} and len(cases) == 25,
            "driver replay differs from the frozen 25-fixture inventory")
    for filename, case in cases.items():
        driver = case["driver"]
        if filename in pinned.SCOPE_REASONS:
            require(driver["status"] == "out-of-scope" and driver["reason"] == pinned.SCOPE_REASONS[filename]
                    and case["replayed"] is False and "shared" not in case and "trace" not in case,
                    f"driver scope differs for {filename}")
            continue
        require(case["replayed"] is True, f"missing shared replay for {filename}")
        trace, shared = case["trace"], case["shared"]
        require(trace["count"] == len(trace["steps"]) and shared["status"] == driver["status"],
                f"shared checker status or trace shape differs for {filename}")
        if filename.startswith("plateau-"):
            require(driver["status"] == "rejected" and driver["reason"] == "undecided-sign" and driver["step"] == 2
                    and shared["reason"] == "undecidedSign" and shared["step"] == 2,
                    f"shared checker rejection differs for {filename}")
            continue
        initial = tuple(map(pinned.decode, trace["initial"]))
        dt = [pinned.decode(step["dt"]) for step in trace["steps"]]
        words = [tuple(map(pinned.decode, step["output"])) for step in trace["steps"]]
        require(Fraction(*trace["widthBudget"]) == Fraction(pinned.FLAGS[3])
                and Fraction(*trace["errorBudget"]) == Fraction(pinned.FLAGS[1]),
                f"driver budgets differ for {filename}")
        expected = oracle_summary(pinned.enclosure(trace["limiter"], trace["method"], pinned.decode(trace["dx"]),
                                                   dt, initial, words))
        require(driver["status"] == "accepted" and shared["summaries"] == expected
                and fraction(max(Fraction(s["width"]) for s in expected)) == driver["maximum_width"]
                and fraction(max(Fraction(s["bound"]) for s in expected)) == driver["maximum_bound"],
                f"shared checker bounds differ for {filename}")


def main(candidate, baseline, lean):
    pinned = driver_support()
    legacy_text = output(COMMANDS["legacy"])
    legacy = observe_native(legacy_text)
    shared = observe_native(output(COMMANDS["shared"]))
    subprocess.run(COMMANDS["oracle"], check=True, stdout=sys.stderr)
    oracle = oracle_observation(pinned)
    compare_observations(legacy, shared, oracle)
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        replay_path = root / "legacy-replay.txt"
        replay_path.write_text(legacy_text)
        pinned.verify_native_replay(replay_path)
        with redirect_stdout(sys.stderr):
            pinned.run_cases(Path(DRIVER).resolve(), candidate, root)
            pinned.compare_legacy(Path(DRIVER).resolve(), candidate, Path(baseline).resolve(),
                                  Path(lean).absolute(), root)
        fixtures = read_driver_cases(pinned, root)
    compare_driver_cases(pinned, fixtures)

    manifest = json.loads(Path("lake-manifest.json").read_text())
    print(json.dumps({
        "candidate": candidate,
        "tested_tree": output(["git", "rev-parse", "HEAD^{tree}"]),
        "lean": output(["lean", "--version"]),
        "platform": f"{platform.system()} {platform.machine()}",
        "mathlib_revision": next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"),
        "lake_manifest_sha256": digest("lake-manifest.json"),
        "build_command": BUILD, "commands": COMMANDS, "driver_baseline": DRIVER_BASELINE,
        "executable_sha256": {"legacy": digest(LEGACY), "shared": digest(SHARED), "driver": digest(DRIVER)},
        "exit_status": 0, "oracle": oracle, "legacy": legacy, "shared": shared,
        "driver_cases": fixtures, "legacy_driver_comparison": "passed",
    }, indent=2))


if __name__ == "__main__":
    main(*sys.argv[1:])
