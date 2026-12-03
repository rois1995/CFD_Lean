#!/usr/bin/env python3
"""Black-box checks of `fv1d --case` (standard library only). Build `fv1d` and `caseCheck` first.

Stated tolerances (measured on the regression cases, with margin):

- Burgers sine, 200 cells, 200 SSPRK3 steps: widths, centers, step count and every dt are bitwise equal to the built-in
  unified run. The initial states differ by at most 224 ulp (8.3e-16 absolute), because the built-in state rounds
  `(tau*(i+0.5))*dx` and the case `(2*pi)*((i+0.5)*dx)` (measured in PR-A). The test allows 256 ulp and 1e-15 at step
  0 and 1e-14 at the final step (measured 1.2e-15): first-order Rusanov is L1-contractive, so the initial gap
  does not grow beyond roundoff accumulation.
- Euler density wave, 80 cells, FE, adaptive: the built-in run uses the exact cell mean, the case 5-point Gauss. The
  5-point Gauss error for this sine is below 1e-20 at h = 1/80, so only roundoff remains (measured 8.2e-15 at step 0).
  The test allows 1e-13 for states and reference, equal step counts and dt within 1e-14 relative (measured 2 ulp).
"""

import csv
import hashlib
import json
import math
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
CASES = ROOT / "cases"
EULER = ["density", "x_momentum_density", "total_energy_density"]
sys.path.insert(0, str(ROOT / "tools"))


def word(x):
    return str(struct.unpack("<Q", struct.pack("<d", x))[0])


def ulps(a, b):
    def key(v):
        i = struct.unpack("<q", struct.pack("<d", v))[0]
        return i if i >= 0 else -(i & 0x7FFFFFFFFFFFFFFF)
    return abs(key(a) - key(b))


def rows(path):
    with Path(path).open(newline="") as file:
        return list(csv.DictReader(file))


def fv1d(*args, revision="regression"):
    return subprocess.run([BIN / "fv1d", *map(str, args)], text=True, capture_output=True, timeout=600,
                          env={**os.environ, "CFDLEAN_REVISION": revision})


def burgers_case(u="0.5 + sin(2*pi*x)", cells=8, scheme=None, time=None, grading=None, **extra):
    return {"schema_version": 1, "model": {"name": "burgers"},
            "mesh": {"cells": cells, "grading": grading or {"kind": "uniform"}},
            "initial_condition": {"sampling": {"kind": "center"}, "u": u},
            "scheme": scheme or {"reconstruction": "first-order"},
            "time": time or {"integrator": "ssprk3", "cfl": 0.2, "steps": 2}, **extra}


def euler_case(gamma=1.4, density="1", velocity="0", pressure="1", cells=8, **extra):
    return {"schema_version": 1, "model": {"name": "euler", "gamma": gamma},
            "mesh": {"cells": cells, "grading": {"kind": "uniform"}},
            "initial_condition": {"sampling": {"kind": "center"}, "density": density, "velocity": velocity,
                                  "pressure": pressure},
            "scheme": {"reconstruction": "first-order"},
            "time": {"integrator": "fe", "cfl": 0.4, "policy": "adaptive", "final_time": 0.1}, **extra}


class CaseRunTests(unittest.TestCase):
    def setUp(self):
        self.tmp = TemporaryDirectory()
        self.root = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def write(self, case, name="case.json"):
        path = self.root / name
        path.write_text(case if isinstance(case, str) else json.dumps(case, indent=1))
        return path

    def run_case(self, case, *args, name="run", every=1, revision="regression"):
        path = case if isinstance(case, Path) else self.write(case)
        directory = self.root / name
        cadence = [] if every is None else ["--snapshot-every", every]
        result = fv1d("--case", path, *args, "--output", directory, *cadence, revision=revision)
        self.assertEqual(result.returncode, 0, result.stderr)
        return directory, json.loads((directory / "run.json").read_text()), result.stdout

    def run_cli(self, *args, name="cli", every=1, revision="regression"):
        directory = self.root / name
        result = fv1d(*args, "--output", directory, "--snapshot-every", every, revision=revision)
        self.assertEqual(result.returncode, 0, result.stderr)
        return directory, json.loads((directory / "run.json").read_text())

    def assert_rejected(self, fragment, *args, case=None, code=1):
        path = self.write(case) if case is not None else None
        directory = self.root / "rejected"
        result = fv1d(*(["--case", path] if path else []), *args, "--output", directory)
        self.assertEqual(result.returncode, code, result.stderr)
        self.assertIn(fragment, result.stderr)
        self.assertFalse(directory.exists(), "an invalid case must not create the output directory")

    # ---------------------------------------------------------------------------------------------------------------
    def test_cli_conflicts(self):
        case = self.write(burgers_case())
        for extra in [["--model", "burgers"], ["--integrator", "fe"], ["--cfl", ".2"], ["--cfl-max", "1"], ["--timestep", "fixed"],
                      ["--final-time", ".1"], ["--steps", "2"], ["--muscl"], ["--limiter", "minmod"], ["--weno"],
                      ["--widths", ".5,.5"]]:
            with self.subTest(extra=extra):
                self.assert_rejected(f"--case cannot be combined with {extra[0]}", "--case", case, *extra)
        self.assert_rejected("--case cannot be combined with the positional argument '8'", "--case", case, "8")
        self.assert_rejected("specify --case only once", "--case", case, "--case", case)
        self.assert_rejected("--cells needs an integer >= 1", "--case", case, "--cells", "0")
        self.assert_rejected("unknown option --bogus", "--case", case, "--bogus")
        widths = burgers_case(cells=4, grading={"kind": "widths", "values": [0.25] * 4})
        self.assert_rejected("--cells 8 conflicts with $.mesh.grading.values (4 widths)", "--cells", "8", case=widths)
        directory, manifest, _ = self.run_case(widths, "--cells", "4")
        self.assertEqual(manifest["case"]["overrides"]["cells"], 4)

    def test_invalid_cases_write_nothing(self):
        self.assert_rejected("$: invalid JSON", case="{not json")
        self.assert_rejected("$.time.cfl: missing required key",
                             case={**burgers_case(), "time": {"integrator": "fe", "steps": 1}})
        self.assert_rejected("$.initial_condition.u: offset 4: unknown name 'z'", case=burgers_case(u="x + z"))
        self.assert_rejected("$.initial_condition.density: density must be positive at cell 0",
                             case=euler_case(density="x - 0.5"))
        self.assert_rejected("$.initial_condition.pressure: averaged pressure must be positive", case=euler_case(
            pressure="if x < 0.5 then 1e-300 else 1", velocity="if x < 0.5 then 1e10 else 0"))
        self.assert_rejected("$.initial_condition.u: non-finite value at cell 1",
                             case=burgers_case(u="1 / (x - 0.1875)", cells=8))
        self.assert_rejected("$.mesh.cells: must be at most 10000000", case=burgers_case(cells=10 ** 8))
        self.assert_rejected("--cells must be at most 10000000", "--cells", "100000000", case=burgers_case())
        self.assert_rejected("$.exact_solution.u: non-finite value", case=burgers_case(
            exact_solution={"sampling": {"kind": "center"}, "u": "log(x - 0.5)"}))
        # Finite at t = 0 but not at the planned final time: rejected before any output, for both kinds of schedule.
        exact = {"sampling": {"kind": "center"}, "u": "log(0.06 - t)"}
        self.assert_rejected("at the planned final time", case=burgers_case(
            exact_solution=exact, time={"integrator": "ssprk3", "cfl": 0.4, "final_time": 0.1}))
        self.assert_rejected("at the planned final time", case=burgers_case(
            exact_solution=exact, time={"integrator": "ssprk3", "cfl": 0.4, "steps": 1000}))

    def test_step_cap(self):
        self.assert_rejected("more than 1000000000 time steps", case=burgers_case(
            time={"integrator": "fe", "cfl": 0.2, "steps": 1000000001}), code=2)
        self.assert_rejected("more than 1000000000 time steps", case=burgers_case(
            time={"integrator": "fe", "cfl": 1e-6, "final_time": 1000}), code=2)
        result = fv1d("--model", "burgers", "4", "--steps", "1000000001")
        self.assertEqual(result.returncode, 2)
        self.assertIn("the run needs more than 1000000000 time steps (step limit)", result.stderr)

    def test_case_cfl_max_controls_stage_stop(self):
        time = {"integrator": "ssprk3", "cfl": .12, "steps": 13}
        case = burgers_case(cells=27, scheme={"reconstruction": "muscl"}, time=time)
        path = self.write(case)
        result = fv1d("--case", path, "--output", self.root / "default")
        self.assertEqual(result.returncode, 0, result.stderr)
        manifest = json.loads((self.root / "default/run.json").read_text())
        self.assertEqual(manifest["steps"], 13)
        self.assertEqual(manifest["parameters"]["cfl_max"], 1)
        self.assertGreater(manifest["run_summary"]["stage_cfl_above_planned"], 0)
        self.assertIn("stage CFL exceeded", result.stderr)

        path = self.write({**case, "time": {**time, "cfl_max": .12}})
        strict = fv1d("--case", path, "--output", self.root / "strict")
        self.assertEqual(strict.returncode, 2, strict.stderr)
        self.assertIn("step 1 stage 2", strict.stderr)
        self.assertFalse((self.root / "strict/run.json").exists())
        self.assert_rejected("$.time.cfl_max: must be greater than or equal to $.time.cfl",
                             case={**case, "time": {**time, "cfl_max": .1}})

    def test_flag_rounding(self):
        for text in [".2", "0.4", "1e-3", "2.5E-1", "0.1e1"]:
            with self.subTest(cfl=text):
                directory, manifest = self.run_cli("--model", "burgers", "4", "--steps", "1", "--cfl", text,
                                                   name=f"cfl{text}")
                self.assertEqual(word(manifest["cfl_limit"]), word(float(text)))
                self.assertEqual(word(manifest["parameters"]["cfl"]), word(float(text)))
                _, manifest = self.run_cli("--model", "burgers", "4", "--steps", "1", "--cfl", text,
                                             "--cfl-max", text, name=f"max{text}")
                self.assertEqual(word(manifest["parameters"]["cfl_max"]), word(float(text)))
                directory, manifest = self.run_cli("--model", "burgers", "4", "--final-time", text, "--cfl", ".2",
                                                   name=f"time{text}")
                self.assertEqual(word(manifest["parameters"]["final_time"]), word(float(text)))

    def test_muscl_default(self):
        widths = {"kind": "widths", "values": [0.125] * 8}
        time = {"integrator": "fe", "cfl": 0.3, "policy": "adaptive", "final_time": 0.05}
        missing, m1, _ = self.run_case(burgers_case(scheme={"reconstruction": "muscl"}, time=time, grading=widths),
                                       name="missing")
        explicit, m2, _ = self.run_case(burgers_case(scheme={"reconstruction": "muscl", "limiter": "none"}, time=time,
                                                     grading=widths), name="explicit")
        cli, m3 = self.run_cli("--model", "burgers", "8", "--muscl", "--integrator", "fe", "--timestep", "adaptive",
                               "--cfl", ".3", "--final-time", ".05", "--widths", ",".join([".125"] * 8))
        self.assertEqual(m1["limiter"], "none")
        for other in (explicit, cli):
            # With explicit widths the built-in sine uses the same centers and tau*x == (2*pi)*x, so all agree bitwise.
            for name in ("mesh.csv", "diagnostics.csv"):
                self.assertEqual((missing / name).read_bytes(), (other / name).read_bytes(), name)
            for snapshot in sorted((missing / "snapshots").glob("*.csv")):
                self.assertEqual(snapshot.read_bytes(), (other / "snapshots" / snapshot.name).read_bytes())

    def test_manifest_provenance(self):
        path = CASES / "burgers-square-wave.json"
        directory, manifest, _ = self.run_case(path, "--cells", "16", name="square", every=3)
        case = manifest["case"]
        digest = subprocess.check_output(["sha256sum", str(path)], text=True).split()[0]
        self.assertEqual(case["sha256"], digest)
        self.assertEqual(case["content"], json.loads(path.read_text()))
        self.assertEqual(case["path"], str(path))
        self.assertEqual(case["overrides"], {"cells": 16, "snapshot_every": 3})
        self.assertEqual(manifest["snapshot_every"], 3)
        self.assertEqual(manifest["mesh"]["kind"], "case-map")
        resolved = case["resolved"]
        self.assertEqual((resolved["cells"], resolved["grading"]), (16, "map"))
        self.assertEqual(resolved["initial_sampling"]["kind"], "composite")
        self.assertIsNone(resolved["exact_sampling"])
        mesh = rows(directory / "mesh.csv")
        widths = [word(float(r["measure"])) for r in mesh]
        compact = lambda words: json.dumps(words, separators=(",", ":")).encode()
        self.assertEqual(resolved["widths_words_sha256"], hashlib.sha256(compact(widths)).hexdigest())
        initial = rows(directory / "snapshots/solution_000000.csv")
        self.assertEqual(resolved["initial_state_words_sha256"],
                         hashlib.sha256(compact([word(float(r["u"])) for r in initial])).hexdigest())
        ic = manifest["parameters"]["initial_condition"]
        self.assertEqual(ic["fields"]["u"], json.loads(path.read_text())["initial_condition"]["u"])
        self.assertEqual([c["name"] for c in ic["constants"]], ["low", "high"])
        # The case snapshot_every is used without a command-line override.
        directory, manifest, _ = self.run_case(self.write({**burgers_case(), "output": {"snapshot_every": 2}}),
                                               name="every", every=None)
        self.assertEqual(manifest["snapshot_every"], 2)
        self.assertIsNone(manifest["case"]["overrides"]["snapshot_every"])

    def test_euler_gamma_and_component_major_hash(self):
        primitives = dict(density="1 + 0.2*sin(2*pi*x)", velocity="0.5", pressure="1")
        runs = {}
        for gamma in (1.4, 2):
            directory, manifest, _ = self.run_case(euler_case(gamma=gamma, **primitives), name=f"g{gamma}")
            runs[gamma] = (directory, manifest)
            self.assertEqual(manifest["parameters"]["gamma"], gamma)
            self.assertEqual(manifest["parameters"]["initial_condition"]["gamma"], gamma)
            initial = rows(directory / "snapshots/solution_000000.csv")
            mesh = rows(directory / "mesh.csv")
            for r, cell in zip(initial, mesh):
                x = float(cell["x"])
                rho = 1 + 0.2 * math.sin(2 * math.pi * x)
                self.assertAlmostEqual(float(r["total_energy_density"]), 1 / (gamma - 1) + 0.5 * rho * 0.25,
                                       delta=1e-14)
            words = [word(float(r[c])) for c in EULER for r in initial]
            self.assertEqual(manifest["case"]["resolved"]["initial_state_words_sha256"],
                             hashlib.sha256(json.dumps(words, separators=(",", ":")).encode()).hexdigest())
            # The first adaptive dt uses the gamma sound speed: dt = cfl * h / max(|u| + sqrt(gamma p / rho)).
            speed = max(0.5 + math.sqrt(gamma * 1 / (1 + 0.2 * math.sin(2 * math.pi * float(c["x"])))) for c in mesh)
            dt = float(rows(directory / "diagnostics.csv")[1]["dt"])
            self.assertAlmostEqual(dt, 0.4 * (1 / 8) / speed, delta=1e-15)
        self.assertNotEqual(rows(runs[1.4][0] / "diagnostics.csv")[1]["dt"], rows(runs[2][0] / "diagnostics.csv")[1]["dt"])
        # Positive pressure means E > m^2 / (2 rho) for every gamma > 1, so admissibility itself does not depend on
        # gamma; gamma changes the conservative energy and the wave speeds, as checked above.

    def test_zero_velocity_burgers(self):
        directory, manifest, _ = self.run_case(burgers_case(u="0", time={"integrator": "ssprk3", "cfl": 0.4,
                                                                         "final_time": 0.1}))
        self.assertEqual(manifest["steps"], 1)
        self.assertEqual(manifest["final_time"], 0.1)
        self.assertTrue(all(float(r["u"]) == 0 for r in rows(directory / "snapshots/solution_000001.csv")))
        self.assert_rejected("zero initial speed requires --final-time", case=burgers_case(u="0"), code=2)

    def test_burgers_regression(self):
        case, cm, stdout = self.run_case(CASES / "burgers-sine.json", name="case", every=200)
        built, bm = self.run_cli("--model", "burgers", "200", "--steps", "200", "--cfl", ".4", name="built", every=200)
        self.assertEqual((case / "mesh.csv").read_bytes(), (built / "mesh.csv").read_bytes())
        self.assertEqual((cm["steps"], cm["mesh"]["kind"]), (bm["steps"], "uniform"))
        dc, db = rows(case / "diagnostics.csv"), rows(built / "diagnostics.csv")
        self.assertEqual([r["dt"] for r in dc], [r["dt"] for r in db])
        start = [(float(a["u"]), float(b["u"])) for a, b in zip(rows(case / "snapshots/solution_000000.csv"),
                                                              rows(built / "snapshots/solution_000000.csv"))]
        self.assertLessEqual(max(ulps(a, b) for a, b in start), 256)
        self.assertLessEqual(max(abs(a - b) for a, b in start), 1e-15)
        final = [(float(a["u"]), float(b["u"])) for a, b in zip(rows(case / "snapshots/solution_000200.csv"),
                                                              rows(built / "snapshots/solution_000200.csv"))]
        self.assertLessEqual(max(abs(a - b) for a, b in final), 1e-14)
        self.assertEqual(cm["exact_real_refinement"], bm["exact_real_refinement"])

    def test_euler_regression(self):
        case, cm, stdout = self.run_case(CASES / "euler-density-wave.json", name="case", every=1000)
        built, bm = self.run_cli("--model", "euler", "80", "--integrator", "fe", "--timestep", "adaptive", "--cfl",
                                 ".4", "--final-time", ".125", name="built", every=1000)
        self.assertIn("L1 errors = ", stdout)
        self.assertEqual(cm["steps"], bm["steps"])
        self.assertEqual(cm["final_time"], bm["final_time"])
        for a, b in zip(rows(case / "diagnostics.csv")[1:], rows(built / "diagnostics.csv")[1:]):
            self.assertLessEqual(abs(float(a["dt"]) / float(b["dt"]) - 1), 1e-14)
        final = f"snapshots/solution_{cm['steps']:06d}.csv"
        for name in ("snapshots/solution_000000.csv", final, "reference.csv"):
            for a, b in zip(rows(case / name), rows(built / name), strict=True):
                for column in EULER:
                    self.assertLessEqual(abs(float(a[column]) - float(b[column])), 1e-13, (name, column))

    def test_e1_and_e1s_examples_as_cases(self):
        budget = ["--e1-budget", "1/1000000000000", "--e1s-budget", "1/1000000000000"]
        for cells, steps, cfl in [(4, 2, 0.12), (4, 2, 0.2)]:
            with self.subTest(cfl=cfl):
                case = burgers_case(cells=cells, time={"integrator": "ssprk3", "cfl": cfl, "policy": "fixed",
                                                       "steps": steps})
                _, cm, _ = self.run_case(case, *budget, name=f"case{cfl}", revision="a" * 40)
                _, bm = self.run_cli("--model", "burgers", str(cells), "--steps", str(steps), "--cfl", str(cfl), *budget,
                                     name=f"built-in{cfl}", revision="a" * 40)
                for key in ("certification", "trajectory_certification"):
                    if cfl == 0.12 and key == "trajectory_certification":
                        continue  # E1S requires CFL <= 0.25 at the represented values; both runs are compared at 0.2.
                    self.assertEqual(cm[key]["status"], "accepted", key)
                    self.assertEqual(cm[key]["status"], bm[key]["status"])
                    self.assertEqual(cm[key]["dx_word"], bm[key]["dx_word"])
                    a = [struct.unpack("<d", struct.pack("<Q", int(w)))[0] for w in cm[key]["input_words"]]
                    b = [struct.unpack("<d", struct.pack("<Q", int(w)))[0] for w in bm[key]["input_words"]]
                    self.assertLessEqual(max(ulps(x, y) for x, y in zip(a, b, strict=True)), 256)

    def test_examples_run_small(self):
        for path, cells in [("burgers-sine.json", 16), ("euler-density-wave.json", 16),
                            ("burgers-square-wave.json", 16), ("euler-periodic-shock-tube.json", 50),
                            ("euler-shock-tube-adaptive.json", 50)]:
            with self.subTest(case=path):
                directory, manifest, _ = self.run_case(CASES / path, "--cells", str(cells), name=path, every=1000)
                self.assertEqual(manifest["mesh"]["cells"], cells)
                check = subprocess.run([BIN / "caseCheck", str(CASES / path), "--cells", str(cells), "--time", "0"],
                                       capture_output=True, text=True)
                self.assertEqual(check.returncode, 0, check.stderr)
                self.assertEqual(json.loads(check.stdout)["sha256"], manifest["case"]["sha256"])

    def test_tools_read_case_runs(self):
        directory, manifest, _ = self.run_case(CASES / "euler-density-wave.json", "--cells", "16", name="wave",
                                               every=5)
        from run_data import Run
        import convergence
        run = Run(directory)
        final = run.read_snapshot(run.paths[manifest["steps"]], manifest["steps"])
        expected = run.read_snapshot(directory / "reference.csv", manifest["steps"]).state
        results = list(convergence.measurements(run, expected, final, 0.0))
        self.assertEqual([r["component"] for r in results], EULER)
        self.assertTrue(all(math.isfinite(r["l1"]) for r in results))
        svg = self.root / "plot.svg"
        result = subprocess.run([sys.executable, ROOT / "tools/plot_run.py", directory, "--save", svg],
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(svg.read_text().startswith("<svg") or "<svg" in svg.read_text())
        # export_vtk is for 2D runs. A 1D case run is rejected like every 1D run.
        result = subprocess.run([sys.executable, ROOT / "tools/export_vtk.py", directory], capture_output=True,
                                text=True)
        self.assertIn("VTK export requires a 2D mesh", result.stderr)


if __name__ == "__main__":
    for name in ("fv1d", "caseCheck"):
        if not (BIN / name).exists():
            sys.exit(f"missing {BIN / name}; run `lake build fv1d caseCheck` first")
    unittest.main()
