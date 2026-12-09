"""Black-box checks for the opt-in structured driver output."""
import csv
from itertools import product

from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import struct
from tempfile import TemporaryDirectory
import unittest
from test_fv1d import CASES, LIMITERS, WENO, case_data, scheme, write_case

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
RECONSTRUCTIONS = {"First order": scheme("first-order"), "WENO-JS5": WENO} | {
    f"MUSCL {name}": scheme("muscl", name) for name in LIMITERS
}
INTEGRATORS = {"FE": "fe", "SSPRK2": "ssprk2", "SSPRK3": "ssprk3"}
MESHES = {"Implicit uniform": None, "Explicit widths": [.0625, .1875, .125, .25, .0625, .0625, .125, .125]}


def coverage():
    source = (ROOT / "specifications/FV1D-unified-proposal.md").read_text().split("## Shared hypotheses")[0]
    table = {}
    for line in source.splitlines():
        if line.startswith(("| Burgers |", "| Euler |")):
            model, reconstruction, integrator, mesh, ids = (
                column.strip().replace("`", "") for column in line.split("|")[1:-1]
            )
            table[model.lower(), reconstruction, integrator, mesh] = ids.replace(" + ", ", ").split(", ")
    return table


def accepted_ids():
    maps = (
        "Burgers-E0", "Burgers-E0c", "FV1D-array", "FV1D-nonuniform-array",
        "FV1D-WENO-reconstruction", "FV1D-unified",
    )
    result_ids = {
        row["id"] for name in maps
        for row in json.loads((ROOT / f"specifications/{name}-results.json").read_text())["results"]
    }
    catalog = json.loads((ROOT / "catalog/theorems.json").read_text())["theorems"]
    return {row["id"] for row in catalog if row["status"] == "accepted"} & result_ids


def rows(path):
    with path.open(newline="") as file:
        return list(csv.DictReader(file))


class RunOutputTests(unittest.TestCase):
    def invoke(self, executable, args, path=None, every=2, revision="regression"):
        output = [] if path is None else ["--output", str(path), "--snapshot-every", str(every)]
        return subprocess.run([BIN / executable, *args, *output], text=True, capture_output=True, timeout=30,
                              env={**os.environ, "CFDLEAN_REVISION": revision})

    def test_deterministic_burgers_stdout(self):
        with TemporaryDirectory() as tmp:
            args = [*write_case(Path(tmp) / "case.json", case_data("burgers", 4, steps=3, cfl=.12)), "--dump"]
            baseline = self.invoke("fv1d", args)
            first, second = Path(tmp) / "first", Path(tmp) / "second"
            for directory in (first, second):
                run = self.invoke("fv1d", args, directory)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertEqual(run.stdout, baseline.stdout)
            contents = {p.relative_to(first): p.read_bytes() for p in first.rglob("*") if p.is_file()}
            self.assertEqual(contents, {p.relative_to(second): p.read_bytes() for p in second.rglob("*") if p.is_file()})
            manifest = json.loads(contents[Path("run.json")])
            self.assertEqual(manifest["revision"], "regression")
            self.assertEqual(manifest["arguments"], args)
            self.assertEqual(manifest["time_integrator"], "ssprk3")
            self.assertEqual(manifest["components"], ["u"])
            self.assertEqual(manifest["certification"]["status"], "ordinary-native")
            self.assertEqual(sorted(p.name for p in (first / "snapshots").iterdir()),
                             ["solution_000000.csv", "solution_000002.csv", "solution_000003.csv"])
            history = rows(first / "diagnostics.csv")
            self.assertEqual([int(r["step"]) for r in history], list(range(4)))
            self.assertAlmostEqual(float(history[-1]["drift_u"]), 0, delta=1e-12)
            final = rows(first / "snapshots/solution_000003.csv")
            for row, value in zip(final, baseline.stdout.splitlines()[-4:], strict=True):
                self.assertAlmostEqual(float(row["u"]), float(value), delta=1e-12)
            self.assertEqual(float(final[-1]["time"]), manifest["final_time"])
            self.assertNotEqual(self.invoke("fv1d", args, first).returncode, 0)
            self.assertEqual(contents[Path("run.json")], (first / "run.json").read_bytes())
            self.assertNotEqual(self.invoke("fv1d", args, Path(tmp) / "invalid", every=0).returncode, 0)


    def test_unified_full_matrix(self):
        expected = coverage()
        self.assertEqual(len(expected), 96)
        valid_ids = accepted_ids()
        with TemporaryDirectory() as tmp:
            matrix = product(("burgers", "euler"), RECONSTRUCTIONS, INTEGRATORS, MESHES)
            for i, (model, method, integrator, mesh) in enumerate(matrix):
                with self.subTest(model=model, method=method, integrator=integrator, mesh=mesh):
                    directory = Path(tmp) / str(i)
                    end = .033 if model == "burgers" else .013
                    case = case_data(model, 8, RECONSTRUCTIONS[method], MESHES[mesh],
                                     integrator=INTEGRATORS[integrator], policy="fixed", final_time=end, cfl=.2)
                    args = [*write_case(directory.with_suffix(".json"), case), "--dump"]
                    run = self.invoke("fv1d", args, directory, every=1)
                    self.assertEqual(run.returncode, 0, run.stderr)
                    strict = directory.with_name(f"strict-{i}")
                    strict_case = case | {"time": case["time"] | {"cfl_max": .2}}
                    strict_args = [*write_case(strict.with_suffix(".json"), strict_case), "--dump"]
                    replay = self.invoke("fv1d", strict_args, strict, every=1)
                    self.assertEqual(replay.returncode, 0, replay.stderr)
                    self.assertEqual(run.stdout, replay.stdout)
                    csv_paths = sorted(p.relative_to(directory) for p in directory.rglob("*.csv"))
                    self.assertEqual(csv_paths, sorted(p.relative_to(strict) for p in strict.rglob("*.csv")))
                    for path in csv_paths:
                        self.assertEqual((directory / path).read_bytes(), (strict / path).read_bytes(), path)
                    manifest = json.loads((directory / "run.json").read_text())
                    strict_manifest = json.loads((strict / "run.json").read_text())
                    self.assertEqual(strict_manifest["parameters"]["cfl_max"], .2)
                    strict_manifest["parameters"]["cfl_max"] = 1
                    self.assertEqual(manifest["arguments"], args)
                    self.assertEqual(strict_manifest["arguments"], strict_args)
                    self.assertEqual(manifest.pop("case")["resolved"], strict_manifest.pop("case")["resolved"])
                    strict_manifest["arguments"] = args
                    self.assertEqual(manifest, strict_manifest)
                    self.assertEqual(manifest["exact_real_refinement"], expected[model, method, integrator, mesh] + ["U-I"])
                    self.assertLessEqual(set(manifest["exact_real_refinement"]), valid_ids)
                    self.assertEqual(manifest["timestep_policy"], "fixed-to-final-time")
                    params = manifest["parameters"]
                    limiter = method.split()[1] if method.startswith("MUSCL") else None
                    reconstruction = "muscl" if limiter else method.lower().replace(" ", "-")
                    self.assertEqual((params["reconstruction"], params["limiter"]), (reconstruction, limiter))
                    self.assertEqual(params["weno_epsilon"], 1e-6 if method == "WENO-JS5" else None)
                    self.assertEqual(params["cfl"], .2)
                    self.assertEqual(params["final_time"], float(end))
                    self.assertEqual(manifest["final_time"], float(end))
                    self.assertEqual(params["steps_planned"], manifest["steps"])
                    self.assertGreaterEqual(manifest["steps"], 2)
                    expected_cert = "ordinary-native" if (model, method, integrator, mesh) == (
                        "burgers", "First order", "SSPRK3", "Implicit uniform",
                    ) else "out-of-scope"
                    self.assertEqual(manifest["certification"]["status"], expected_cert)
                    history = rows(directory / "diagnostics.csv")[1:]
                    self.assertEqual(float(history[-1]["time"]), float(end))
                    self.assertEqual({row["dt"] for row in history}, {history[-1]["dt"]})
                    self.assertTrue(all(0 <= float(row["cfl_used"]) <= .2 * (1 + 1e-12) for row in history))
                    for snapshot in (directory / "snapshots").glob("*.csv"):
                        for row in rows(snapshot):
                            state = [float(row[key]) for key in manifest["components"]]
                            self.assertTrue(all(map(math.isfinite, state)))
                            if model == "euler":
                                rho, momentum, energy = state
                                self.assertGreater(rho, 0)
                                self.assertGreater(energy - momentum * momentum / (2 * rho), 0)
                    for key in manifest["components"]:
                        self.assertTrue(all(abs(float(row[f"drift_{key}"])) <= 2e-12 for row in history))


    def test_unified_fixed_steps_manifest(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp) / "fixed"
            args = write_case(directory.with_suffix(".json"), case_data("burgers", 5, steps=3, cfl=.12))
            run = self.invoke("fv1d", args, directory, every=1)
            self.assertEqual(run.returncode, 0, run.stderr)
            manifest = json.loads((directory / "run.json").read_text())
            self.assertEqual(manifest["timestep_policy"], "fixed-steps")
            self.assertEqual(manifest["parameters"]["steps_planned"], 3)
            self.assertIsNone(manifest["parameters"]["final_time"])

    def test_unified_euler_fe_adaptive_clip(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for i, (method, mesh) in enumerate(product(("First order", "MUSCL minmod", "WENO-JS5"), MESHES)):
                with self.subTest(method=method, mesh=mesh):
                    directory = root / str(i)
                    args = write_case(directory.with_suffix(".json"),
                                      case_data("euler", 8, RECONSTRUCTIONS[method], MESHES[mesh]))
                    run = self.invoke("fv1d", args, directory, every=1)
                    self.assertEqual(run.returncode, 0, run.stderr)
                    history = rows(directory / "diagnostics.csv")[1:]
                    self.assertGreater(len({row["dt"] for row in history[:-1]}), 1)
                    self.assertLess(float(history[-1]["dt"]), float(history[-2]["dt"]))
                    self.assertEqual(float(history[-1]["time"]), .125)
                    manifest = json.loads((directory / "run.json").read_text())
                    self.assertEqual(manifest["timestep_policy"], "adaptive-clipped")
                    self.assertIsNone(manifest["parameters"]["steps_planned"])


    def test_unified_stops_without_completion_manifest(self):
        unlimited = scheme("muscl", "none")
        cases = [
            (case_data("burgers", 8, unlimited, steps=6, cfl=.8, cfl_max=.8),
             1, "stage 2", "CFL stop", True),
            (case_data("burgers", 8, unlimited, policy="adaptive", final_time=.2, cfl=.4, cfl_max=.4),
             1, "stage 2", "CFL stop", True),
            (case_data("burgers", 8, scheme("muscl", "superbee"), MESHES["Explicit widths"],
                       integrator="fe", final_time=.065, cfl=.2, cfl_max=.2),
             7, "stage 1", "CFL stop", True),
            (case_data("euler", 8, integrator="ssprk2", policy="fixed", steps=1, cfl=100, cfl_max=100),
             1, "stage 2", "inadmissible Euler state", False),
            (case_data("euler", 8, integrator="fe", policy="fixed", steps=1, cfl=100, cfl_max=100),
             1, "stage final", "inadmissible Euler state", False),
        ]
        with TemporaryDirectory() as tmp:
            for i, (case, step, stage, message, cfl) in enumerate(cases):
                with self.subTest(case=case):
                    directory = Path(tmp) / str(i)
                    args = write_case(directory.with_suffix(".json"), case)
                    result = self.invoke("fv1d", args, directory)
                    self.assertEqual(result.returncode, 2, result.stderr)
                    self.assertRegex(result.stderr, rf"step {step} {stage} cell [0-7]: {message}")
                    if cfl:
                        self.assertIn("nu_eff=", result.stderr)
                        self.assertIn("NU=", result.stderr)
                        self.assertIn("NUMAX=", result.stderr)
                    self.assertFalse((directory / "run.json").exists())
                    self.assertEqual([int(row["step"]) for row in rows(directory / "diagnostics.csv")], list(range(step)))
                    self.assertTrue((directory / "snapshots/solution_000000.csv").is_file())

    def test_planning_cfl_and_stage_stop_threshold(self):
        case = case_data("burgers", 27, scheme("muscl"), steps=13, cfl=.12)
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            args = [*write_case(root / "default.json", case), "--dump"]
            result = self.invoke("fv1d", args, root / "default", every=1)
            self.assertEqual(result.returncode, 0, result.stderr)
            manifest = json.loads((root / "default/run.json").read_text())
            self.assertEqual(manifest["steps"], 13)
            self.assertEqual(manifest["parameters"]["cfl_max"], 1)
            summary = manifest["run_summary"]
            maximum = summary["max_stage_cfl"]
            self.assertTrue(.12 < maximum <= 1)
            count = summary["stage_cfl_above_planned"]
            self.assertGreater(count, 0)
            history = rows(root / "default/diagnostics.csv")[1:]
            self.assertEqual(max(float(row["cfl_used"]) for row in history), maximum)
            self.assertEqual(result.stderr.count("warning:"), 1)
            self.assertIn(f"at {count} FE inputs", result.stderr)
            self.assertIn("steps = 13", result.stdout)

            case["time"]["cfl_max"] = .12
            strict_args = write_case(root / "strict.json", case)
            strict = self.invoke("fv1d", strict_args, root / "strict", every=1)
            self.assertEqual(strict.returncode, 2, strict.stderr)
            self.assertIn("step 1 stage 2 cell 6: CFL stop", strict.stderr)
            self.assertIn("NUMAX=1.200000000000e-1", strict.stderr)
            self.assertFalse((root / "strict/run.json").exists())

            high_args = write_case(root / "high.json", case_data("burgers", 6, scheme("muscl"), steps=1, cfl=.9))
            high = self.invoke("fv1d", high_args, root / "high", every=1)
            self.assertEqual(high.returncode, 2, high.stderr)
            self.assertIn("step 1 stage 2", high.stderr)
            self.assertIn("NUMAX=1.000000000000e0", high.stderr)
            effective = high.stderr.split("nu_eff=", 1)[1].split(",", 1)[0]
            self.assertGreater(float(effective), 1)
            self.assertFalse((root / "high/run.json").exists())

    def test_invalid_cfl_max_writes_nothing(self):
        cases = [
            ({"cfl_max": value}, "$.time.cfl_max: must be greater than zero") for value in (0, -1)
        ] + [
            ({"cfl_max": "inf"}, "$.time.cfl_max: expected a number"),
            ({"cfl_max": "nan"}, "$.time.cfl_max: expected a number"),
            ({"cfl_max": .2}, "$.time.cfl_max: must be greater than or equal to $.time.cfl"),
            ({"cfl": 1.1}, "$.time.cfl_max: must be greater than or equal to $.time.cfl"),
        ]
        with TemporaryDirectory() as tmp:
            for i, (extra, message) in enumerate(cases):
                with self.subTest(extra=extra):
                    directory = Path(tmp) / str(i)
                    args = write_case(directory.with_suffix(".json"), case_data("burgers", 4, steps=1, **extra))
                    result = self.invoke("fv1d", args, directory)
                    self.assertEqual(result.returncode, 1)
                    self.assertIn(message, result.stderr)
                    self.assertFalse(directory.exists())
                    self.assertFalse(result.stdout)

    def test_unified_e1s_policies(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            fixed_steps, final_time, adaptive = (root / name for name in ("steps", "time", "adaptive"))
            budget = ["--e1s-budget", "1/1000000000000", "--e1-budget", "1/1000000000000"]
            for directory, time in [
                (fixed_steps, {"steps": 2}),
                (final_time, {"final_time": .04}),
                (adaptive, {"policy": "adaptive", "final_time": .04}),
            ]:
                args = write_case(directory.with_suffix(".json"), case_data("burgers", 4, cfl=.2, **time))
                result = self.invoke("fv1d", [*args, *budget], directory, revision="a" * 40)
                self.assertEqual(result.returncode, 0, result.stderr)
            manifests = [json.loads((d / "run.json").read_text()) for d in (fixed_steps, final_time, adaptive)]
            for key in ("trajectory_certification", "certification"):
                self.assertEqual(manifests[0][key]["status"], "accepted")
                self.assertEqual(manifests[1][key]["status"], "accepted")
                self.assertEqual(manifests[2][key]["status"], "out-of-scope")

    def test_e1_only_covers_first_stage(self):
        def floats(words):
            return [struct.unpack(">d", int(word).to_bytes(8, "big"))[0] for word in words]

        def flux(a, b):
            return (a*a/2 + b*b/2)/2 - max(abs(a), abs(b))/2*(b-a)

        args = ["--case", CASES / "burgers-sine-e1.json"]
        revision = "a" * 40
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            baseline = root / "baseline"
            self.assertEqual(self.invoke("fv1d", args, baseline).returncode, 0)
            for budget, status in (("1/1000000000000", "accepted"), ("0/1", "rejected")):
                directory = root / status
                run = self.invoke("fv1d", [*args, "--e1-budget", budget], directory, revision=revision)
                self.assertEqual(run.returncode, 0, run.stderr)
                certificate = json.loads((directory / "run.json").read_text())["certification"]
                self.assertEqual(certificate["status"], status)
                self.assertEqual(certificate["checker_result"], status == "accepted")
                self.assertEqual(certificate["native_execution"], "assumed-faithful")
                self.assertEqual((certificate["run_step"], certificate["ssprk_stage"]), (1, 1))
                self.assertEqual(certificate["claimed_build_revision"], revision)
                self.assertEqual(certificate["executable_sha256"], hashlib.sha256((BIN / "fv1d").read_bytes()).hexdigest())
                # E1 example words from develop at edb61fdd.
                self.assertEqual(certificate["dt_word"], "4582820557261820198")
                self.assertEqual(certificate["input_words_sha256"],
                                 "ae5a2ff8c5f095702e3ca7b0d84913b0e63d74b31cc9ccf0f2000cb8ddbfa448")
                self.assertEqual(certificate["output_words"], [
                    "4607574712867310586", "4607891290577176413", "13814313162594631594", "13818211031362583278",
                ])
                words = certificate["input_words"]
                self.assertEqual(certificate["input_words_sha256"],
                                 hashlib.sha256(json.dumps(words, separators=(",", ":")).encode()).hexdigest())
                initial = floats(words)
                self.assertEqual(initial, [float(r["u"]) for r in rows(baseline / "snapshots/solution_000000.csv")])
                observed = floats(certificate["output_words"])
                state = list(map(Fraction, initial))
                dx, dt = map(Fraction, floats([certificate["dx_word"], certificate["dt_word"]]))
                exact = [a + dt * (-(flux(a, state[(i+1) % len(state)]) - flux(state[i-1], a)) / dx)
                         for i, a in enumerate(state)]
                error = max(abs(Fraction(v) - r) for v, r in zip(observed, exact, strict=True))
                self.assertEqual(error <= Fraction(budget), certificate["checker_result"])
                self.assertEqual((directory / "snapshots/solution_000002.csv").read_bytes(),
                                 (baseline / "snapshots/solution_000002.csv").read_bytes())
            for name, case in [
                ("weno", case_data("burgers", 4, WENO, steps=2, cfl=.12)),
                ("muscl", case_data("burgers", 4, scheme("muscl"), final_time=.02)),
                ("explicit", case_data("burgers", 4, widths=[.25]*4, steps=2, cfl=.12)),
                ("zero", case_data("burgers", 4, steps=0)),
            ]:
                directory = root / name
                command = write_case(directory.with_suffix(".json"), case)
                run = self.invoke("fv1d", [*command, "--e1-budget", "1/1"], directory)
                self.assertEqual(run.returncode, 0, run.stderr)
                cert = json.loads((directory / "run.json").read_text())["certification"]
                self.assertEqual(cert["status"], "out-of-scope")
                self.assertNotIn("checker_result", cert)
            for extra in (["1/0"], ["-1/2"], ["1"], ["1/2", "--e1-budget", "1/2"]):
                self.assertNotEqual(self.invoke("fv1d", [*args, "--e1-budget", *extra], root / "invalid").returncode, 0)
            self.assertNotEqual(self.invoke("fv1d", [*args, "--e1-budget", "1/2"]).returncode, 0)
            self.assertNotEqual(self.invoke("fv1d", [*args, "--e1-budget", "1/2"], root / "unidentified").returncode, 0)

    def test_e1s_complete_first_order_run(self):
        def decode(word):
            return struct.unpack(">d", int(word).to_bytes(8, "big"))[0]

        def flux(a, b):
            return (a*a/2 + b*b/2)/2 - max(abs(a), abs(b))/2*(b-a)

        def euler(dx, dt, state):
            return [u + dt * (-(flux(u, state[(i+1) % len(state)]) - flux(state[i-1], u)) / dx)
                    for i, u in enumerate(state)]

        args = ["--case", CASES / "burgers-sine-e1s.json"]
        revision = "a" * 40
        budget = "1/1000000000000"
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            ordinary, checked = root / "ordinary", root / "checked"
            self.assertEqual(self.invoke("fv1d", args, ordinary).returncode, 0)
            run = self.invoke("fv1d", [*args, "--e1s-budget", budget, "--e1-budget", budget],
                              checked, every=1, revision=revision)
            self.assertEqual(run.returncode, 0, run.stderr)
            manifest = json.loads((checked / "run.json").read_text())
            self.assertEqual(manifest["format_version"], 1)
            self.assertEqual(manifest["certification"]["status"], "accepted")
            self.assertNotIn("trajectory_certification", json.loads((ordinary / "run.json").read_text()))
            cert = manifest["trajectory_certification"]
            self.assertEqual(cert["status"], "accepted")
            self.assertIs(cert["checker_result"], True)
            self.assertEqual(cert["claimed_build_revision"], revision)
            self.assertEqual(cert["executable_sha256"], hashlib.sha256((BIN / "fv1d").read_bytes()).hexdigest())
            self.assertEqual(cert["native_execution"], "assumed-faithful")
            self.assertEqual(cert["coefficient_words"], cert["expected_coefficient_words"])
            words = cert["input_words"]
            self.assertEqual(cert["input_words_sha256"],
                             hashlib.sha256(json.dumps(words, separators=(",", ":")).encode()).hexdigest())
            # E1S example input and complete trace (dt and stage words) from develop at edb61fdd.
            self.assertEqual(cert["input_words_sha256"],
                             "ae5a2ff8c5f095702e3ca7b0d84913b0e63d74b31cc9ccf0f2000cb8ddbfa448")
            trace = json.dumps(cert["trace"], sort_keys=True, separators=(",", ":")).encode()
            self.assertEqual(hashlib.sha256(trace).hexdigest(),
                             "68ada18ef529180610908ddba3748cea010c75b41c7c77d946ed022e1ae227ce")
            self.assertEqual(cert["steps"], len(cert["trace"]))
            self.assertEqual(cert["steps"], 2)
            machine = list(map(decode, words))
            self.assertEqual(machine, [float(r["u"]) for r in rows(checked / "snapshots/solution_000000.csv")])
            exact = list(map(Fraction, machine))
            dx, radius = (Fraction(decode(cert[k])) for k in ("dx_word", "box_radius_word"))
            bounds = list(map(Fraction, cert["weighted_l1_prefix_bounds"]))
            cell_bounds = list(map(Fraction, cert["per_cell_prefix_bounds"]))
            self.assertEqual(bounds[0], 0)
            self.assertEqual(cell_bounds, [b / dx for b in bounds])
            self.assertEqual(Fraction(cert["weighted_l1_total_bound"]), bounds[-1])
            for k, step in enumerate(cert["trace"], 1):
                dt = Fraction(decode(step["dt_word"]))
                self.assertLessEqual(4 * radius * dt, dx)
                stages = [list(map(decode, step[key])) for key in ("first", "second", "blend", "third", "output")]
                self.assertTrue(all(abs(Fraction(v)) <= radius for stage in stages for v in stage))
                e1, e2, r2, e3, r3 = map(Fraction, step["budgets"])
                self.assertEqual([e1, e2, r2, e3, r3], [Fraction(budget)] * 5)
                b = Fraction(2, 3) * ((e1 + e2) / 4 + r2 + e3) + r3 + radius / 2**54
                self.assertEqual(bounds[k], bounds[k - 1] + len(machine) * dx * b)
                second = euler(dx, dt, euler(dx, dt, exact))
                blend = [(3*u + v)/4 for u, v in zip(exact, second, strict=True)]
                exact = [(u + 2*v)/3 for u, v in zip(exact, euler(dx, dt, blend), strict=True)]
                machine = stages[-1]
                error = [abs(Fraction(u) - v) for u, v in zip(machine, exact, strict=True)]
                self.assertLessEqual(dx * sum(error), bounds[k])
                self.assertLessEqual(max(error), cell_bounds[k])
                self.assertEqual(machine, [float(r["u"]) for r in rows(
                    checked / f"snapshots/solution_{k:06d}.csv")])
            self.assertEqual((checked / "snapshots/solution_000002.csv").read_bytes(),
                             (ordinary / "snapshots/solution_000002.csv").read_bytes())
            for name, case, b, status in [
                ("default-cfl", case_data("burgers", 4, steps=2), budget, "rejected"),
                ("large-cfl-max", case_data("burgers", 4, steps=2, cfl_max=10), budget, "rejected"),
                ("zero-budget", case_data("burgers", 4, steps=2, cfl=.2), "0/1", "rejected"),
                ("limited", case_data("burgers", 4, scheme("muscl", "minmod"), steps=2, cfl=.2), budget, "out-of-scope"),
                ("weno", case_data("burgers", 4, WENO, steps=2, cfl=.2), budget, "out-of-scope"),
                ("explicit", case_data("burgers", 4, widths=[.25]*4, steps=2, cfl=.2), budget, "out-of-scope"),
                ("zero-steps", case_data("burgers", 4, steps=0), budget, "out-of-scope"),
                ("euler", case_data("euler", 4), budget, "out-of-scope"),
            ]:
                directory = root / name
                command = write_case(directory.with_suffix(".json"), case)
                run = self.invoke("fv1d", [*command, "--e1s-budget", b], directory, revision=revision)
                self.assertEqual(run.returncode, 0, run.stderr)
                evidence = json.loads((directory / "run.json").read_text())["trajectory_certification"]
                self.assertEqual(evidence["status"], status)
                self.assertNotIn("weighted_l1_total_bound", evidence)
            for extra in (["1/0"], ["-1/2"], ["1"], ["1/2", "--e1s-budget", "1/2"]):
                self.assertNotEqual(self.invoke("fv1d", [*args, "--e1s-budget", *extra], root / "invalid").returncode, 0)
            self.assertNotEqual(self.invoke("fv1d", [*args, "--e1s-budget", budget]).returncode, 0)
            self.assertNotEqual(self.invoke("fv1d", [*args, "--e1s-budget", budget], root / "unidentified").returncode, 0)

    def test_graded_euler_final_and_reference(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp) / "wave"
            args = write_case(directory.with_suffix(".json"), case_data("euler", 4, widths=[.1,.2,.3,.4]))
            run = self.invoke("fv1d", args, directory, 100)
            self.assertEqual(run.returncode, 0, run.stderr)
            manifest = json.loads((directory / "run.json").read_text())
            self.assertEqual(manifest["mesh"]["kind"], "case-widths")
            self.assertEqual(manifest["final_time"], .125)
            self.assertEqual(manifest["parameters"]["gamma"], 2)
            self.assertEqual(manifest["certification"]["status"], "out-of-scope")
            self.assertEqual(len(list((directory / "snapshots").iterdir())), 2)
            ref = rows(directory / manifest["reference"])
            self.assertEqual([float(r["measure"]) for r in ref], [.1, .2, .3, .4])
            self.assertAlmostEqual(float(ref[0]["density"]), 1 + (0 - math.cos(-.3 * math.pi))/1.6)

    def test_2d_conservative_state_and_exchange(self):
        args = ["--case", str(ROOT / "cases/fixed-euler-triangles.json"), "--dump"]
        with TemporaryDirectory() as tmp:
            directory = Path(tmp) / "triangles"
            run = self.invoke("fv2d", args, directory)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual(run.stdout, self.invoke("fv2d", args).stdout)
            self.assertEqual(json.loads((directory / "run.json").read_text())["certification"]["status"], "out-of-scope")
            mesh = rows(directory / "mesh.csv")
            self.assertEqual([float(r["measure"]) for r in mesh], [1, 2])
            self.assertEqual(float(mesh[0]["x"]), 4/3)
            self.assertEqual(len(mesh[1]["vertices"].split("|")), 3)
            history = rows(directory / "diagnostics.csv")
            self.assertEqual(float(history[1]["boundary_rate_total_energy_density"]), -36)
            self.assertEqual(float(history[1]["integral_total_energy_density"]), 39.5)
            final = rows(directory / "snapshots/solution_000001.csv")
            self.assertEqual(float(final[1]["y_momentum_density"]), -4)


if __name__ == "__main__":
    unittest.main()
