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

from convergence import burgers_mean, validate
from run_data import Run

TOOLS = Path(__file__).resolve().parent
SOLVER = TOOLS.parent / ".lake/build/bin/fv1d"


class ConvergenceTests(unittest.TestCase):
    def study(self, root, case, *args):
        return subprocess.run([sys.executable, TOOLS / "convergence.py", root,
                               "--solver", SOLVER, "--model", case, "--resolutions", "8,16",
                               "--revision", "ci-fixture", *args], capture_output=True, text=True)

    def test_density_wave_reuses_cell_reference(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp) / "wave"
            result = self.study(directory, "euler")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("L1 order", result.stdout)
            summary = json.loads((directory / "convergence.json").read_text())
            self.assertEqual(summary["solver_sha256"], hashlib.sha256(SOLVER.read_bytes()).hexdigest())
            self.assertEqual([row["revision"] for row in summary["runs"]], ["ci-fixture"] * 2)
            rows = summary["results"]
            self.assertEqual(len(rows), 6)
            with (directory / "convergence.csv").open() as file:
                self.assertEqual(len(list(csv.DictReader(file))), 6)
            coarse, fine = [r for r in rows if r["component"] == "density"]
            self.assertEqual(coarse["final_time"], fine["final_time"])
            self.assertEqual(fine["final_time"], .125)
            self.assertIsNone(coarse["order_l1"])
            self.assertAlmostEqual(fine["order_l1"], math.log2(coarse["l1"] / fine["l1"]), places=12)
            self.assertGreater(fine["order_l1"], .5)
            self.assertAlmostEqual(fine["integral_drift"], 0, delta=1e-12)
            run = Run(directory / "n8")
            with self.assertRaisesRegex(ValueError, "final time"):
                validate(run, "euler", "first-order", 8, .1)
            with self.assertRaisesRegex(ValueError, "uniform periodic"):
                validate(run, "euler", "first-order", 16, .125)
            with self.assertRaisesRegex(ValueError, "backend or scheme"):
                validate(run, "euler", "muscl", 8, .125)

    def test_smooth_burgers(self):
        self.assertAlmostEqual(burgers_mean(0, .25, 0), .5 + 2/math.pi, places=13)
        self.assertAlmostEqual(burgers_mean(0, 1, .04), .5, places=13)
        with TemporaryDirectory() as tmp:
            directory = Path(tmp) / "burgers"
            result = self.study(directory, "burgers", "--method", "muscl")
            self.assertEqual(result.returncode, 0, result.stderr)
            summary = json.loads((directory / "convergence.json").read_text())
            coarse, fine = summary["results"]
            for row in (coarse, fine):
                self.assertAlmostEqual(row["final_time"], .04, places=13)
                self.assertAlmostEqual(row["integral_drift"], 0, delta=1e-12)
            self.assertGreater(fine["order_l1"], .5)
            bad = self.study(Path(tmp) / "invalid", "burgers", "--time", "0.2")
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("pre-shock", bad.stderr)

    def test_weno_uses_the_same_step_count_at_the_target(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp) / "weno"
            result = self.study(directory, "burgers", "--method", "weno-js5")
            self.assertEqual(result.returncode, 0, result.stderr)
            rows = json.loads((directory / "convergence.json").read_text())["results"]
            self.assertEqual([(r["steps"], r["final_time"]) for r in rows], [(4, .04), (8, .04)])


if __name__ == "__main__":
    unittest.main()
