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
from itertools import product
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

    def assert_rejected(self, fragment, *args, case=None, code=1):
        path = self.write(case) if case is not None else None
        directory = self.root / "rejected"
        result = fv1d(*(["--case", path] if path else []), *args, "--output", directory)
        self.assertEqual(result.returncode, code, result.stderr)
        self.assertIn(fragment, result.stderr)
        self.assertFalse(result.stdout)
        self.assertFalse(directory.exists(), "an invalid case must not create the output directory")
        return result

    def test_uniform_barth_jespersen_manifest(self):
        spatial = {"reconstruction": "muscl", "limiter": "barth-jespersen"}
        for case in (burgers_case(scheme=spatial), euler_case(scheme=spatial)):
            name = case["model"]["name"]
            with self.subTest(model=name):
                _, manifest, _ = self.run_case(case, name=name)
                self.assertEqual(manifest["limiter"], "barth-jespersen")
                self.assertEqual(manifest["parameters"]["limiter"], "barth-jespersen")
                self.assertEqual(manifest["exact_real_refinement"], [])
        self.assert_rejected("certificate requests for this uniform slope use mc", "--e1-budget", "1/1",
                             case=burgers_case(scheme=spatial))

    # ---------------------------------------------------------------------------------------------------------------
    def test_cli_conflicts(self):
        case = self.write(burgers_case())
        retired = [
            (["--model", "burgers"], "model.name"),
            (["--integrator", "fe"], "time.integrator"),
            (["--cfl", ".2"], "time.cfl"),
            (["--cfl=.2"], "time.cfl"),
            (["--cfl-max", "1"], "time.cfl_max"),
            (["--timestep", "fixed"], "time.policy"),
            (["--final-time", ".1"], "time.final_time"),
            (["--steps", "2"], "time.steps"),
            (["--muscl"], "scheme.reconstruction"),
            (["--limiter", "minmod"], "scheme.reconstruction and scheme.limiter"),
            (["--weno"], "scheme.reconstruction"),
            (["--widths", ".5,.5"], "mesh.grading"),
        ]
        for extra, key in retired:
            for prefix in ([], ["--case", case]):
                with self.subTest(extra=extra, prefix=prefix):
                    flag = extra[0].split("=")[0]
                    rejected = self.assert_rejected(f"{flag} was retired; set {key}", *prefix, *extra)
                    self.assertIn("docs/guides/case-files.md", rejected.stderr)
        for prefix in ([], ["--case", case]):
            rejected = self.assert_rejected("positional argument '8' was retired", *prefix, "8")
            self.assertIn("mesh.cells", rejected.stderr)
            self.assertIn("docs/guides/case-files.md", rejected.stderr)
        self.assert_rejected("usage: fv1d --case FILE")
        self.assertIn("usage: fv1d --case FILE", fv1d().stderr)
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

    def test_case_time_rounding(self):
        for text in ["0.2", "0.4", "1e-3", "2.5E-1", "0.1e1"]:
            with self.subTest(value=text):
                for key in ("cfl", "cfl_max", "final_time"):
                    time = {"integrator": "fe", "cfl": .2 if key == "final_time" else .0001}
                    if key != "final_time":
                        time["steps"] = 1
                    time[key] = 1234567
                    case = burgers_case(cells=4, time=time)
                    raw = json.dumps(case).replace("1234567", text)
                    _, manifest, _ = self.run_case(raw, name=f"{key}{text}")
                    self.assertEqual(word(manifest["parameters"][key]), word(float(text)))

    def test_muscl_default(self):
        widths = {"kind": "widths", "values": [0.125] * 8}
        time = {"integrator": "fe", "cfl": 0.3, "policy": "adaptive", "final_time": 0.05}
        missing, m1, _ = self.run_case(burgers_case(scheme={"reconstruction": "muscl"}, time=time, grading=widths),
                                       name="missing")
        explicit, m2, _ = self.run_case(burgers_case(scheme={"reconstruction": "muscl", "limiter": "none"}, time=time,
                                                     grading=widths), name="explicit")
        self.assertEqual((m1["limiter"], m2["limiter"]), ("none", "none"))
        for path in missing.rglob("*.csv"):
            self.assertEqual(path.read_bytes(), (explicit / path.relative_to(missing)).read_bytes(), path)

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
        self.assert_rejected("zero initial speed requires time.final_time", case=burgers_case(u="0"), code=2)

    def test_original_case_outputs(self):
        # CSVs from the same cases and cadence on the amendment-2 base (22bf0fcf).
        expected = {
            "burgers-sine.json": "3058734ee7cf13f4627ae2bdc5c6b3fd6d15632d125df3703e269d9fcbb7ef39",
            "euler-density-wave.json": "a58241b2627f8e17b1fe8b4a9e8e183918593456e55eeb9fd085ca36406536c5",
            "burgers-square-wave.json": "4d0c65f5f836cb30f19cd7a856c3eff39bb2c51271e38fd35aded409629e5ea7",
            "euler-periodic-shock-tube.json": "12311dfe98e7eec0037b31070da764bfd2fed02e42f12564733b870739835ed9",
            "euler-shock-tube-adaptive.json": "1debd78c5067e7402c4a3c21ed0283c1e1fe7481fb5ee39057cb81cc5f8b55d4",
        }
        for name, digest in expected.items():
            with self.subTest(case=name):
                directory, _, _ = self.run_case(CASES / name, name=name, every=1000)
                data = b"".join(path.read_bytes() for path in sorted(directory.rglob("*.csv")))
                self.assertEqual(hashlib.sha256(data).hexdigest(), digest)

    def test_euler_gauss_continuity(self):
        directory, manifest, stdout = self.run_case(CASES / "euler-density-wave.json", every=1000)
        self.assertIn("L1 errors = ", stdout)
        self.assertEqual((manifest["steps"], manifest["final_time"]), (95, .125))
        for filename, time in (("snapshots/solution_000000.csv", 0), ("reference.csv", .125)):
            for row in rows(directory / filename):
                width, x = float(row["measure"]), float(row["x"])
                rho = 1 + math.sin(math.tau * (x - 2*time)) * (math.sin(math.pi * width) / width) / 8
                for column, expected in zip(EULER, (rho, 2*rho, 1+2*rho), strict=True):
                    self.assertAlmostEqual(float(row[column]), expected, delta=1e-13)

    def test_advection_signed_translation(self):
        base = json.loads((CASES / "advection-sine.json").read_text())
        plans = []
        for velocity in [1, -1, 0]:
            with self.subTest(velocity=velocity):
                case = base | {"model": {"name": "advection", "velocity": velocity},
                               "exact_solution": {"sampling": {"kind": "center"},
                                                  "u": f"2 + sin(2*pi*(x - ({velocity})*t))"}}
                path = self.write(case, f"advection-{velocity}.json")
                directory, manifest, _ = self.run_case(path, name=f"advection-{velocity}")
                self.assertEqual((manifest["model"], manifest["flux"], manifest["components"]),
                                 ("advection", "upwind", ["u"]))
                self.assertEqual(manifest["parameters"]["velocity"], velocity)
                self.assertEqual(manifest["exact_real_refinement"], [])
                snapshots = directory / "snapshots"
                initial = rows(snapshots / "solution_000000.csv")
                final = rows(max(snapshots.glob("*.csv")))
                reference = rows(directory / "reference.csv")
                time = manifest["final_time"]
                for computed, expected in zip(final, reference, strict=True):
                    value = 2 + math.sin(2 * math.pi * (float(computed["x"]) - velocity * time))
                    self.assertAlmostEqual(float(expected["u"]), value, delta=2e-13)
                    self.assertAlmostEqual(float(computed["u"]), value, delta=0.03)
                history = rows(directory / "diagnostics.csv")
                if velocity:
                    plans.append((manifest["parameters"]["steps_planned"], [row["dt"] for row in history]))
                else:
                    self.assertEqual(manifest["steps"], 1)
                    self.assertEqual([x["u"] for x in initial], [x["u"] for x in final])
        self.assertEqual(plans[0], plans[1])

    def test_advection_constant_selector_matrix(self):
        schemes = [{"reconstruction": "first-order"}, {"reconstruction": "weno-js5"}]
        schemes.extend({"reconstruction": "muscl", "limiter": limiter}
                       for limiter in ["none", "minmod", "mc", "superbee", "vanleer", "vanalbada"])
        meshes = [{"kind": "uniform"}, {"kind": "widths", "values": [.0625, .1875, .125, .25, .0625, .0625, .125, .125]}]
        for i, (grading, scheme, method) in enumerate(product(meshes, schemes, ["fe", "ssprk2", "ssprk3"])):
            with self.subTest(grading=grading["kind"], scheme=scheme, method=method):
                case = burgers_case(u="2", grading=grading, scheme=scheme,
                                    time={"integrator": method, "cfl": 0.2, "steps": 2})
                case["model"] = {"name": "advection", "velocity": -1}
                directory, manifest, _ = self.run_case(case, name=f"advection-selector-{i}")
                self.assertEqual(manifest["steps"], 2)
                final = rows(directory / "snapshots/solution_000002.csv")
                for row in final:
                    self.assertAlmostEqual(float(row["u"]), 2, delta=1e-12)

    def test_examples_run_small(self):
        overrides = {"burgers-sine.json": 16, "euler-density-wave.json": 16, "burgers-square-wave.json": 16,
                     "euler-periodic-shock-tube.json": 50, "euler-shock-tube-adaptive.json": 50}
        for source in sorted(CASES.glob("*.json")):
            case = json.loads(source.read_text())
            if case["schema_version"] != 1:
                continue
            path = source.name
            cells = overrides.get(path, case["mesh"]["cells"])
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
