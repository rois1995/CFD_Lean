"""Native regressions for the periodic schema-v2 Burgers case route."""
from fractions import Fraction as Q
import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from test_fv2d import BINARY, CASES, ROOT, Run, study

sys.path.insert(0, str(ROOT / "benchmarks/ReviewCases"))
from md_burgers_2d_oracle import euler, fixture

CASES_2D = sorted(CASES.glob("burgers2d-*.json"))


def center_field(rows):
    """Piecewise constants on logical rectangles, sampled at the centers."""
    n = len(rows)

    def partition(values, coordinate):
        result = str(values[-1])
        for i in reversed(range(n - 1)):
            result = f"(if {coordinate} < {(i+1)/n:.17g} then {values[i]} else {result})"
        return result

    return partition([partition(row, "x - s*y") for row in rows], "y")


class PeriodicBurgers(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)

    def case(self, suffix=""):
        return json.loads((CASES / f"burgers2d-sine{suffix}.json").read_text())

    def solve(self, name, case, *args):
        path = self.root / f"{name}.json"
        path.write_text(json.dumps(case))
        out = self.root / name
        proc = subprocess.run([BINARY, "--case", path, "--output", out, *args],
                              capture_output=True, text=True)
        return proc, out

    def success(self, name, case, *args):
        proc, out = self.solve(name, case, *args)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        return Run(out)

    def test_combinations_and_one_step(self):
        data = (-2, 0, -1, 4)
        for family, shear in (("", Q(0)), ("-sheared", Q(1, 2))):
            for suffix, mode in (("", "first"), ("-muscl", "none"), ("-bj", "bj")):
                case = self.case(family + suffix)
                case["initial_condition"] = {"sampling": {"kind": "center"},
                                             "u": center_field([data[:2], data[2:]])}
                for integrator in ("fe", "ssprk2", "ssprk3"):
                    case["time"] = {"integrator": integrator, "policy": "fixed",
                                    "cfl": 0.25, "final_time": 0.0078125}
                    run = self.success(f"{family}-{mode}-{integrator}", case, "--cells", "2")
                    self.assertEqual(run.manifest["steps"], 1)
                    ids = [f"MD-BURGERS-2D-{x}" for x in "CKRE"]
                    if integrator != "fe":
                        ids.append("MD-BURGERS-2D-S")
                    self.assertEqual(run.manifest["exact_real_refinement"], ids)
                    self.assertEqual(run.manifest["model"], "burgers")
                    self.assertEqual(run.manifest["flux"], "rusanov")
                    self.assertEqual(tuple(p["u"] for p in run.snapshot(0).state.values()), data)
                    if integrator == "fe":
                        expected = euler(dict(enumerate(map(Q, data))), fixture(shear), mode, Q(1, 128))
                        for i, value in run.at_time().state.items():
                            self.assertAlmostEqual(value["u"], float(expected[i]), delta=2e-13)

    def test_benchmark_sampling_and_schedules(self):
        self.assertEqual(len(CASES_2D), 7)
        for path in CASES_2D:
            case = json.loads(path.read_text())
            self.assertEqual(float(next(c["value"] for c in case["constants"] if c["name"] == "s")),
                             case["mesh"]["shear"])
        for family in ("", "-sheared"):
            for n in (16, 32, 64, 128):
                case = self.case(family)
                case["time"] = {"integrator": "fe", "cfl": 0.25, "steps": 0}
                run = self.success(f"zero{family}-{n}", case, "--cells", str(n))
                self.assertEqual(run.manifest["steps"], 0)
                q = 1/n
                sinc = math.sin(math.pi*q)/(math.pi*q)
                for i, value in run.snapshot(0).state.items():
                    y, x = divmod(i, n)
                    analytic = 1 + sinc*sinc*math.sin(2*math.pi*((x+0.5)*q+(y+0.5)*q))/4
                    self.assertAlmostEqual(value["u"], analytic, delta=5e-15)
        case = self.case()
        case["initial_condition"]["u"] = "1"
        case["time"] = {"integrator": "fe", "cfl": 0.25, "steps": 2}
        run = self.success("fixed-steps", case, "--cells", "2")
        self.assertEqual(run.manifest["steps"], 2)
        self.assertAlmostEqual(run.manifest["final_time"], 0.125, delta=2e-15)
        case["time"] = {"integrator": "ssprk2", "policy": "adaptive", "cfl": 0.25, "final_time": 0.1}
        run = self.success("adaptive", case, "--cells", "2")
        self.assertEqual(run.manifest["final_time"], 0.1)
        self.assertAlmostEqual(float(run.history[-1]["dt"]), 0.0375, delta=2e-15)

    def test_zero_initial_speed(self):
        case = self.case()
        case["initial_condition"]["u"] = "0"
        case["time"] = {"integrator": "ssprk3", "policy": "fixed", "cfl": 0.25, "final_time": 0.125}
        run = self.success("zero-speed", case, "--cells", "2")
        self.assertEqual(run.manifest["steps"], 1)
        self.assertEqual(run.manifest["final_time"], 0.125)
        self.assertEqual(run.manifest["run_summary"]["max_stage_cfl"], 0)
        self.assertTrue(all(cell["u"] == 0 for cell in run.at_time().state.values()))

    def test_later_stage_cfl_stop_and_invalid_input(self):
        case = self.case("-sheared-muscl")
        case["mesh"]["cells"] = 3
        case["initial_condition"] = {"sampling": {"kind": "center"},
                                     "u": center_field([[1, -3, -4], [-4, -1, -2], [-3, 3, -1]])}
        case["time"] = {"integrator": "ssprk3", "cfl": 1, "cfl_max": 1, "steps": 1}
        proc, out = self.solve("stage-stop", case)
        self.assertEqual(proc.returncode, 2, proc.stderr)
        self.assertIn("step 1 stage 2", proc.stderr)
        self.assertIn("CFL stop", proc.stderr)
        self.assertFalse((out / "run.json").exists())
        self.assertEqual(len(list((out / "snapshots").glob("*.csv"))), 1)
        for flag in ("--e1-budget", "--e1s-budget", "--e1i-budget", "--e1e-budget"):
            proc, out = self.solve(flag[2:], case, f"{flag}=1")
            self.assertEqual(proc.returncode, 1)
            self.assertIn("do not support certification budgets", proc.stderr)
            self.assertFalse(out.exists())
        case["model"]["velocity"] = [1, 1]
        proc, out = self.solve("velocity", case)
        self.assertEqual(proc.returncode, 1)
        self.assertIn("$.model.velocity", proc.stderr)
        self.assertFalse(out.exists())

    def test_study_and_exact_solution(self):
        source = CASES / "burgers2d-sine-sheared-bj.json"
        study(self.root / "study", BINARY, source, [4, 8, 16], None)
        report = json.loads((self.root / "study/convergence.json").read_text())
        self.assertEqual([row["n"] for row in report["results"]], [4, 8])
        with self.assertRaisesRegex(ValueError, "doublings"):
            study(self.root / "non-nested", BINARY, source, [4, 6], None)
        case = self.case()
        case["initial_condition"]["u"] = "1"
        case["exact_solution"] = case["initial_condition"]
        run = self.success("exact", case, "--cells", "2")
        self.assertEqual(run.manifest["reference"], "reference.csv")


if __name__ == "__main__":
    unittest.main()
