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

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
LIMITERS = ("none", "minmod", "mc", "superbee", "vanleer", "vanalbada")
RECONSTRUCTIONS = {"First order": [], "WENO-JS5": ["--weno"]} | {
    f"MUSCL {name}": ["--limiter", name] for name in LIMITERS
}
INTEGRATORS = {"FE": "fe", "SSPRK2": "ssprk2", "SSPRK3": "ssprk3"}
MESHES = {"Implicit uniform": [], "Explicit widths": [
    "--widths", ".0625,.1875,.125,.25,.0625,.0625,.125,.125",
]}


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

    def test_deterministic_burgers_and_legacy_stdout(self):
        args = ["--model", "burgers", "4", "3", ".12", "--dump"]
        baseline = self.invoke("fv1d", args)
        with TemporaryDirectory() as tmp:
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
                    end = ".033" if model == "burgers" else ".013"
                    flags = [*RECONSTRUCTIONS[method], *MESHES[mesh]]
                    run = self.invoke("fv1d", ["--model", model, "8", "--integrator", INTEGRATORS[integrator],
                                      "--final-time", end, "--cfl", ".2", *flags], directory, every=1)
                    self.assertEqual(run.returncode, 0, run.stderr)
                    manifest = json.loads((directory / "run.json").read_text())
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


    def test_muscl_shorthand_by_mode(self):
        configurations = [
            ("burgers", "fe", ["E0c-S"]),
            ("euler", "fe", ["U-L2"]),
            ("euler", "ssprk2", ["U-L2", "U-S1"]),
            ("euler", "ssprk3", ["U-L2", "U-S1"]),
        ]
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for i, (model, integrator, ids) in enumerate(configurations):
                target = ".033" if model == "burgers" else ".013"
                args = ["--model", model, "8", "--integrator", integrator,
                        "--final-time", target, "--cfl", ".2", "--dump"]
                with self.subTest(model=model, integrator=integrator):
                    shorthand, explicit = root / f"short{i}", root / f"explicit{i}"
                    first = self.invoke("fv1d", [*args, "--muscl"], shorthand, every=1)
                    second = self.invoke("fv1d", [*args, "--limiter", "none"], explicit, every=1)
                    self.assertEqual(first.returncode, 0, first.stderr)
                    self.assertEqual(second.returncode, 0, second.stderr)
                    self.assertEqual(first.stdout, second.stdout)
                    self.assertIn("muscl(none)", first.stdout)
                    self.assert_same_muscl_run(shorthand, explicit, "none", ids + ["U-I"])
            shorthand, explicit = root / "legacy-short", root / "legacy-explicit"
            args = ["--model", "euler", "8", "--dump"]
            first = self.invoke("fv1d", [*args, "--muscl"], shorthand, every=1)
            second = self.invoke("fv1d", [*args, "--limiter", "minmod"], explicit, every=1)
            self.assertEqual(first.returncode, 0, first.stderr)
            self.assertEqual(second.returncode, 0, second.stderr)
            self.assertEqual(first.stdout, second.stdout)
            self.assertIn("MUSCL-minmod", first.stdout)
            self.assert_same_muscl_run(shorthand, explicit, "minmod", None)

    def assert_same_muscl_run(self, shorthand, explicit, limiter, refinement_ids):
        def contents(directory):
            return {p.relative_to(directory): p.read_bytes() for p in directory.rglob("*")
                    if p.is_file() and p.name != "run.json"}

        self.assertEqual(contents(shorthand), contents(explicit))
        first = json.loads((shorthand / "run.json").read_text())
        second = json.loads((explicit / "run.json").read_text())
        first.pop("arguments")
        second.pop("arguments")
        self.assertEqual(first, second)
        self.assertEqual(first["limiter"], limiter)
        if refinement_ids is None:
            self.assertNotIn("exact_real_refinement", first)
        else:
            self.assertEqual(first["parameters"]["limiter"], limiter)
            self.assertEqual(first["exact_real_refinement"], refinement_ids)

    def test_unified_burgers_ssprk3_parity(self):
        parity_meshes = ([], ["--widths", ".1875,.1875,.25,.1875,.1875"])
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for i, (method, mesh) in enumerate(product(RECONSTRUCTIONS, parity_meshes)):
                with self.subTest(method=method, mesh=mesh):
                    legacy, unified = root / f"l{i}", root / f"u{i}"
                    prefix = ["--model", "burgers", "5"]
                    flags = [*RECONSTRUCTIONS[method], *mesh]
                    first = self.invoke("fv1d", [*prefix, "3", ".12", *flags], legacy, every=1)
                    second = self.invoke("fv1d", [*prefix, "--integrator", "ssprk3", "--timestep", "fixed",
                                                  "--steps", "3", "--cfl", ".12", *flags], unified, every=1)
                    self.assertEqual(first.returncode, 0, first.stderr)
                    self.assertEqual(second.returncode, 0, second.stderr)
                    legacy_dt = rows(legacy / "diagnostics.csv")[1]["dt"]
                    unified_dt = rows(unified / "diagnostics.csv")[1]["dt"]
                    if method in ("MUSCL none", "WENO-JS5"):
                        # The legacy dt uses mean speeds. These faces change the maximum on this fixture.
                        if method == "WENO-JS5" and mesh:
                            self.assertGreater(float(unified_dt), float(legacy_dt))
                        else:
                            self.assertLess(float(unified_dt), float(legacy_dt))
                        self.assertAlmostEqual(float(legacy_dt), float(unified_dt), delta=.0016)
                        get_u = lambda d: [float(row["u"]) for row in rows(d / "snapshots/solution_000003.csv")]
                        for a, b in zip(get_u(legacy), get_u(unified), strict=True):
                            self.assertAlmostEqual(a, b, delta=.022)
                    else:
                        self.assertEqual(legacy_dt, unified_dt)
                        expected = [(p.name, p.read_bytes()) for p in sorted((legacy / "snapshots").glob("*.csv"))]
                        actual = [(p.name, p.read_bytes()) for p in sorted((unified / "snapshots").glob("*.csv"))]
                        self.assertEqual(actual, expected)
                    manifest = json.loads((unified / "run.json").read_text())
                    self.assertEqual(manifest["timestep_policy"], "fixed-steps")
                    self.assertEqual(manifest["parameters"]["steps_planned"], 3)
                    self.assertIsNone(manifest["parameters"]["final_time"])

    def test_unified_euler_fe_parity_and_adaptive_clip(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for i, (method, mesh) in enumerate(product(("First order", "MUSCL minmod", "WENO-JS5"), MESHES)):
                with self.subTest(method=method, mesh=mesh):
                    legacy, unified = root / f"l{i}", root / f"u{i}"
                    args = ["--model", "euler", "8", *RECONSTRUCTIONS[method], *MESHES[mesh]]
                    first = self.invoke("fv1d", args, legacy, every=1)
                    second = self.invoke("fv1d", [*args, "--integrator", "fe", "--timestep", "adaptive",
                                                  "--cfl", "0.4", "--final-time", ".125"], unified, every=1)
                    self.assertEqual(first.returncode, 0, first.stderr)
                    self.assertEqual(second.returncode, 0, second.stderr)
                    expected = list(sorted((legacy / "snapshots").glob("*.csv")))
                    actual = list(sorted((unified / "snapshots").glob("*.csv")))
                    self.assertEqual([p.read_bytes() for p in actual], [p.read_bytes() for p in expected])
                    history = rows(unified / "diagnostics.csv")[1:]
                    self.assertEqual([row["dt"] for row in history],
                                     [row["dt"] for row in rows(legacy / "diagnostics.csv")[1:]])
                    self.assertGreater(len({row["dt"] for row in history[:-1]}), 1)
                    self.assertLess(float(history[-1]["dt"]), float(history[-2]["dt"]))
                    self.assertEqual(float(history[-1]["time"]), .125)
                    manifest = json.loads((unified / "run.json").read_text())
                    self.assertEqual(manifest["timestep_policy"], "adaptive-clipped")
                    self.assertIsNone(manifest["parameters"]["steps_planned"])


    def test_unified_stops_without_completion_manifest(self):
        cases = [
            (["--model", "burgers", "8", "--limiter", "none", "--steps", "6", "--cfl", ".8"],
             1, "stage 2", "CFL stop", True),
            (["--model", "burgers", "8", "--limiter", "none", "--timestep", "adaptive",
              "--final-time", ".2", "--cfl", ".4"], 1, "stage 2", "CFL stop", True),
            (["--model", "burgers", "8", "--integrator", "fe", "--limiter", "superbee",
              "--final-time", ".065", "--cfl", ".2", *MESHES["Explicit widths"]],
             7, "stage 1", "CFL stop", True),
            (["--model", "euler", "8", "--integrator", "ssprk2", "--steps", "1", "--cfl", "100"],
             1, "stage 2", "inadmissible Euler state", False),
            (["--model", "euler", "8", "--integrator", "fe", "--steps", "1", "--cfl", "100"],
             1, "stage final", "inadmissible Euler state", False),
        ]
        with TemporaryDirectory() as tmp:
            for i, (args, step, stage, message, cfl) in enumerate(cases):
                with self.subTest(args=args):
                    directory = Path(tmp) / str(i)
                    result = self.invoke("fv1d", args, directory)
                    self.assertEqual(result.returncode, 2, result.stderr)
                    self.assertRegex(result.stderr, rf"step {step} {stage} cell [0-7]: {message}")
                    if cfl:
                        self.assertIn("nu_eff=", result.stderr)
                        self.assertIn("NU=", result.stderr)
                    self.assertFalse((directory / "run.json").exists())
                    self.assertEqual([int(row["step"]) for row in rows(directory / "diagnostics.csv")], list(range(step)))
                    self.assertTrue((directory / "snapshots/solution_000000.csv").is_file())

    def test_unified_e1s_parity(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            legacy, unified, final_time, adaptive = (root / name for name in ("legacy", "unified", "time", "adaptive"))
            prefix = ["--model", "burgers", "4"]
            budget = ["--e1s-budget", "1/1000000000000", "--e1-budget", "1/1000000000000"]
            for directory, flags in [
                (legacy, ["2", ".2"]), (unified, ["--steps", "2", "--cfl", ".2"]),
                (final_time, ["--final-time", ".04", "--cfl", ".2"]),
                (adaptive, ["--timestep", "adaptive", "--final-time", ".04", "--cfl", ".2"]),
            ]:
                result = self.invoke("fv1d", [*prefix, *flags, *budget], directory, revision="a" * 40)
                self.assertEqual(result.returncode, 0, result.stderr)
            manifests = [json.loads((d / "run.json").read_text()) for d in (legacy, unified, final_time, adaptive)]
            for key in ("trajectory_certification", "certification"):
                self.assertEqual(manifests[0][key], manifests[1][key])
                self.assertEqual(manifests[1][key]["status"], "accepted")
                self.assertEqual(manifests[2][key]["status"], "accepted")
                self.assertEqual(manifests[3][key]["status"], "out-of-scope")

    def test_e1_only_covers_first_stage(self):
        def floats(words):
            return [struct.unpack(">d", int(word).to_bytes(8, "big"))[0] for word in words]

        def flux(a, b):
            return (a*a/2 + b*b/2)/2 - max(abs(a), abs(b))/2*(b-a)

        args = ["--model", "burgers", "4", "2", ".12"]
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
            for name, arguments in [
                ("weno", [*args, "--weno"]),
                ("muscl", [*args, "--muscl"]),
                ("explicit", [*args, "--widths", ".25,.25,.25,.25"]),
                ("zero", ["--model", "burgers", "4", "0"]),
            ]:
                directory = root / name
                run = self.invoke("fv1d", [*arguments, "--e1-budget", "1/1"], directory)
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

        args = ["--model", "burgers", "4", "2", ".2"]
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
            for name, command, b, status in [
                ("default-cfl", args[:-1], budget, "rejected"),
                ("zero-budget", args, "0/1", "rejected"),
                ("limited", [*args, "--muscl"], budget, "out-of-scope"),
                ("weno", [*args, "--weno"], budget, "out-of-scope"),
                ("explicit", [*args, "--widths", ".25,.25,.25,.25"], budget, "out-of-scope"),
                ("zero-steps", ["--model", "burgers", "4", "0"], budget, "out-of-scope"),
                ("euler", ["--model", "euler", "4"], budget, "out-of-scope"),
            ]:
                directory = root / name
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
            run = self.invoke("fv1d", ["--model", "euler", "4", "--widths", ".1,.2,.3,.4"], directory, 100)
            self.assertEqual(run.returncode, 0, run.stderr)
            manifest = json.loads((directory / "run.json").read_text())
            self.assertEqual(manifest["mesh"]["kind"], "explicit-widths")
            self.assertEqual(manifest["final_time"], .125)
            self.assertEqual(manifest["parameters"]["gamma"], 2)
            self.assertEqual(manifest["certification"]["status"], "out-of-scope")
            self.assertEqual(len(list((directory / "snapshots").iterdir())), 2)
            ref = rows(directory / manifest["reference"])
            self.assertEqual([float(r["measure"]) for r in ref], [.1, .2, .3, .4])
            self.assertAlmostEqual(float(ref[0]["density"]), 1 + (0 - math.cos(-.3 * math.pi))/1.6)

    def test_2d_conservative_state_and_exchange(self):
        args = ["--model", "euler", "--mesh", "triangles", "--dump"]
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
