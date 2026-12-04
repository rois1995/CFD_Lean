"""Cheap end-to-end tests for the empirical convergence workflows."""
import csv
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from convergence import burgers_mean
from run_data import Run

TOOLS = Path(__file__).resolve().parent
SOLVER = TOOLS.parent / ".lake/build/bin/fv1d"


class ConvergenceTests(unittest.TestCase):
    def test_smooth_burgers_characteristics(self):
        self.assertAlmostEqual(burgers_mean(0, .25, 0), .5 + 2/math.pi, places=13)
        self.assertAlmostEqual(burgers_mean(0, 1, .04), .5, places=13)
        # Amendment-2 built-in studies at N=8,16 and T=.04 on 22bf0fcf.
        baselines = [
            ("first-order", {}, .12, (.9322477210792574, .829186342116927, .5986597135082)),
            ("muscl", {"limiter": "minmod"}, .12, (1.1235977639873889, 1.1547381451589747, .993609791326476)),
            ("weno-js5", {}, .13, (1.8729894231797946, 1.8625115644520982, 2.0278812199686524)),
        ]
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            template = json.loads((TOOLS.parent / "cases/burgers-sine-characteristics.json").read_text())
            for method, extra, cfl, expected in baselines:
                with self.subTest(method=method):
                    case = template | {"scheme": {"reconstruction": method, **extra},
                                       "time": template["time"] | {"cfl": cfl}}
                    source = root / f"{method}.json"
                    source.write_text(json.dumps(case))
                    directory = root / method
                    result = self.case_study(directory, source, "--reference", "burgers-characteristics", sizes="8,16")
                    self.assertEqual(result.returncode, 0, result.stderr)
                    summary = json.loads((directory / "convergence.json").read_text())
                    self.assertEqual(summary["reference_mode"], "burgers-characteristics")
                    coarse, fine = summary["results"]
                    self.assertEqual([(r["steps"], r["final_time"]) for r in (coarse, fine)], [(4, .04), (8, .04)])
                    for row in (coarse, fine):
                        self.assertAlmostEqual(row["integral_drift"], 0, delta=1e-12)
                    for norm, order in zip(("l1", "l2", "linf"), expected, strict=True):
                        self.assertAlmostEqual(fine[f"order_{norm}"], order, delta=1e-10)

    def test_characteristic_reference_guards(self):
        mode = ("--reference", "burgers-characteristics")
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            uniform = {"kind": "uniform"}
            source = self.smooth_case(root / "post-shock.json", uniform, final_time=1/math.tau)
            other = json.loads(source.read_text())
            other["time"]["final_time"] = .04
            other["initial_condition"]["u"] = "0.5 + cos(2*pi*x)"
            wrong = root / "wrong-expression.json"
            wrong.write_text(json.dumps(other))
            for path, message in [(source, "pre-shock time.final_time"),
                                  (wrong, "requires Burgers with initial_condition.u"),
                                  (TOOLS.parent / "cases/euler-density-wave.json", "requires Burgers")]:
                with self.subTest(path=path):
                    directory = root / "invalid"
                    result = self.case_study(directory, path, *mode)
                    self.assertEqual(result.returncode, 2, result.stderr)
                    self.assertIn(message, result.stderr)
                    self.assertFalse(directory.exists())

    def case_study(self, directory, source, *args, sizes="16,32,64"):
        return subprocess.run([sys.executable, TOOLS / "convergence.py", directory, "--solver", SOLVER,
                               "--case", source, "--resolutions", sizes, "--revision", "ci-fixture", *args],
                              capture_output=True, text=True, timeout=60)

    def smooth_case(self, path, grading, limiter=None, **time_overrides):
        time = {"integrator": "ssprk3", "cfl": .12, "policy": "fixed"}
        time.update(time_overrides or {"final_time": .04})
        scheme = {"reconstruction": "first-order"} if limiter is None else {
            "reconstruction": "muscl", "limiter": limiter,
        }
        case = {
            "schema_version": 1,
            "model": {"name": "burgers"},
            "mesh": {"cells": 16, "grading": grading},
            "initial_condition": {"u": "0.5 + sin(2*pi*x)", "sampling": {"kind": "gauss", "points": 5}},
            "scheme": scheme,
            "time": time,
        }
        path.write_text(json.dumps(case), encoding="utf-8")
        return path

    def test_exact_case_study_and_provenance(self):
        source = TOOLS.parent / "cases/euler-density-wave.json"
        with TemporaryDirectory() as tmp:
            directory = Path(tmp) / "wave"
            result = self.case_study(directory, source)
            self.assertEqual(result.returncode, 0, result.stderr)
            report = json.loads((directory / "convergence.json").read_text())
            self.assertEqual(report["reference_mode"], "exact")
            digest = hashlib.sha256(source.read_bytes()).hexdigest()
            self.assertEqual(report["case"], {"path": str(source), "sha256": digest,
                                             "content": json.loads(source.read_text())})
            rows = report["results"]
            density = [row for row in rows if row["component"] == "density"]
            self.assertEqual([r["resolution"] for r in density], [16, 32, 64])
            self.assertIsNone(density[0]["order_l1"])
            self.assertTrue(all(.8 < r["order_l1"] < 1.05 for r in density[1:]))
            with (directory / "convergence.csv").open(newline="") as file:
                self.assertEqual(len(list(csv.DictReader(file))), len(rows))
            for n, run in zip((16, 32, 64), report["runs"], strict=True):
                manifest = json.loads((directory / run["directory"] / "run.json").read_text())
                self.assertEqual(run["directory"], f"N{n}")
                self.assertEqual(run["argv"], [str(SOLVER), "--case", str(source), "--cells", str(n),
                                              "--output", str(directory / f"N{n}"), "--snapshot-every", "1000000000"])
                self.assertEqual(run["revision"], "ci-fixture")
                self.assertEqual(manifest["case"]["sha256"], digest)
                self.assertEqual(manifest["final_time"], .125)
                self.assertEqual(run["run_summary"], manifest["run_summary"])
                self.assertEqual(run["cfl_max"], manifest["parameters"]["cfl_max"])
                self.assertEqual(run["cfl_max"], 1)

    def test_self_convergence_on_uniform_and_map_meshes(self):
        gradings = ({"kind": "uniform"}, {"kind": "map", "expression": "xi - 0.1*sin(2*pi*xi)/(2*pi)"})
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for grading in gradings:
                for limiter, (low, high) in ((None, (.85, 1.15)), ("minmod", (1.45, 2.15))):
                    name = f"{grading['kind']}-{limiter}"
                    with self.subTest(case=name):
                        source = self.smooth_case(root / f"{name}.json", grading, limiter)
                        directory = root / name
                        reference = ("--reference", "self") if limiter else ()
                        result = self.case_study(directory, source, *reference)
                        self.assertEqual(result.returncode, 0, result.stderr)
                        self.assertIn("Self-convergence", result.stdout)
                        report = json.loads((directory / "convergence.json").read_text())
                        self.assertEqual(report["reference_mode"], "self")
                        coarse, fine = report["results"]
                        self.assertEqual((coarse["resolution"], fine["resolution"]), (16, 32))
                        self.assertEqual([run["resolution"] for run in report["runs"]], [16, 32, 64])
                        self.assertIsNone(coarse["order_l1"])
                        self.assertTrue(low < fine["order_l1"] < high, fine)
                        for norm in ("l1", "l2", "linf"):
                            self.assertAlmostEqual(fine[f"order_{norm}"], math.log2(coarse[norm] / fine[norm]), places=12)
                        left, right = (Run(directory / f"N{n}") for n in (16, 32))
                        state, children = left.at_time().state, right.at_time().state
                        errors = []
                        weights = [float(left.mesh[i]["measure"]) for i in range(16)]
                        for i in range(16):
                            a, b = 2*i, 2*i + 1
                            wa, wb = (float(right.mesh[j]["measure"]) for j in (a, b))
                            errors.append(abs(state[i]["u"] - (wa*children[a]["u"] + wb*children[b]["u"]) / (wa + wb)))
                        self.assertAlmostEqual(coarse["l1"], math.fsum(w*e for w, e in zip(weights, errors)) / math.fsum(weights))
                        self.assertAlmostEqual(coarse["linf"], max(errors))

    def test_case_preflight_rejects_unsupported_studies(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            uniform, geometric = {"kind": "uniform"}, {"kind": "geometric", "ratio": 1.01}
            widths = {"kind": "widths", "values": [1/16] * 16}
            cases = (
                ("widths", self.smooth_case(root / "widths.json", widths), "16,32", (), "widths grading fixes"),
                ("wrong-width-count", root / "widths.json", "8,16", (), "widths grading fixes"),
                ("steps", self.smooth_case(root / "steps.json", uniform, steps=2), "16,32", (), "time.final_time"),
                ("graded", self.smooth_case(root / "graded.json", geometric), "16,32", (), "geometric meshes are not nested"),
                ("not-doubled", self.smooth_case(root / "smooth.json", uniform), "16,32,48", (), "resolutions that double"),
                ("missing-exact", root / "smooth.json", "16,32", ("--reference", "exact"), "requires an exact_solution"),
            )
            for name, source, sizes, options, expected in cases:
                with self.subTest(case=name):
                    directory = root / name
                    result = self.case_study(directory, source, *options, sizes=sizes)
                    self.assertEqual(result.returncode, 2, result.stderr)
                    self.assertIn(expected, result.stderr)
                    self.assertFalse(directory.exists())

    def test_stage_cfl_note_and_failed_case(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = self.smooth_case(root / "unlimited.json", {"kind": "uniform"}, "none",
                                      policy="adaptive", final_time=.04)
            directory = root / "study"
            result = self.case_study(directory, source, sizes="27,54")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Two levels give one difference.", result.stdout)
            self.assertIn("Note: stage CFL exceeded the planning CFL", result.stdout.splitlines()[-1])
            report = json.loads((directory / "convergence.json").read_text())
            self.assertGreater(report["runs"][0]["run_summary"]["stage_cfl_above_planned"], 0)
            self.assertEqual(len(report["results"]), 1)
            self.assertIsNone(report["results"][0]["order_l1"])

            strict = self.smooth_case(root / "strict.json", {"kind": "uniform"}, "none",
                                      policy="adaptive", final_time=.04, cfl_max=.12)
            direct = subprocess.run([SOLVER, "--case", strict, "--cells", "27"],
                                    capture_output=True, text=True, timeout=60)
            self.assertEqual(direct.returncode, 2, direct.stderr)
            stopped = root / "stopped"
            result = self.case_study(stopped, strict, sizes="27,54")
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertEqual(result.stderr, "convergence: N=27: solver exited 2\n" + direct.stderr)
            self.assertFalse((stopped / "N54").exists())
            self.assertFalse((stopped / "convergence.csv").exists())
            self.assertFalse((stopped / "convergence.json").exists())

    def test_retired_options_and_aliases(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp) / "study"
            for flag, value, key in [
                ("--model", "burgers", "model.name"),
                ("--method", "muscl", "scheme.reconstruction"),
                ("--time", ".04", "time.final_time"),
                ("--cfl", ".12", "time.cfl"),
            ]:
                result = self.case_study(directory, TOOLS.parent / "cases/burgers-sine.json", flag, value)
                self.assertEqual(result.returncode, 2)
                self.assertIn(f"{flag} was retired; set {key}", result.stderr)
                self.assertIn("docs/guides/case-files.md", result.stderr)
            for alias in ("euler", "burgers"):
                result = self.case_study(directory, alias)
                self.assertEqual(result.returncode, 2)
                self.assertIn("--case requires a JSON file", result.stderr)
            self.assertFalse(directory.exists())


if __name__ == "__main__":
    unittest.main()
