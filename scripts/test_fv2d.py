"""Native regressions for the fixed-mesh fixture and periodic scalar routes."""
from contextlib import redirect_stdout
import hashlib
import io
import json
import math
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / ".lake/build/bin/fv2d"
sys.path.insert(0, str(ROOT / "tools"))
from periodic_convergence import study
from run_data import Run


class FixedMeshDriver(unittest.TestCase):
    def check_run(self, model, mesh, expected):
        output = subprocess.check_output([BINARY, "--model", model, "--mesh", mesh, "--dump"], text=True)
        rows = {}
        for line in output.splitlines():
            label, *values = line.split()
            rows.setdefault(label, []).append([float(x) for x in values])
        self.assertEqual(set(rows), set(expected))
        for label, values in expected.items():
            self.assertEqual(len(rows[label]), len(values), label)
            for row, reference in zip(rows[label], values):
                self.assertEqual(len(row), len(reference), label)
                for x, y in zip(row, reference):
                    self.assertAlmostEqual(x, float(Fraction(y)), delta=1e-6, msg=label)
        for before, rate, after in zip(rows["before"][0], rows["boundary"][0], rows["after"][0]):
            self.assertAlmostEqual(after, before - rate / 8, delta=1e-6)

    def test_scalar_triangles(self):
        self.check_run("scalar", "triangles", dict(before=[[12]], boundary=[[21]], after=[["75/8"]],
                       face=[[6]], cell=[["3/2"], ["63/16"]]))

    def test_scalar_patch(self):
        self.check_run("scalar", "patch", dict(before=[[10]], boundary=[[18]], after=[["31/4"]],
                       face=[[2], [4], [-2], [-4]], cell=[["7/8"], ["21/8"], ["5/4"], [3]]))

    def test_euler_oblique_exchange(self):
        self.check_run("euler", "triangles", dict(before=[[10, 10, -10, 35]], boundary=[[-6, -11, 16, -36]],
                       after=[["43/4", "91/8", -12, "79/2"]], face=[[-17, "-49/2", 32, -82]],
                       cell=[["27/8", "59/16", -4, "51/4"], ["59/16", "123/32", -4, "107/8"]]))

    def test_euler_patch_freestream(self):
        total = [[8, 8, -8, 28]]
        self.check_run("euler", "patch", dict(before=total, boundary=[[0]*4], after=total,
                       face=[[2, 7, -2, 12]]*2 + [[-2, -2, 7, -12]]*2, cell=[[2, 2, -2, 7]]*4))

    def test_cli(self):
        self.assertNotIn("cell", subprocess.check_output([BINARY, "--model", "euler"], text=True))
        for args in [[], ["--model", "unknown"], ["--model", "euler", "--mesh", "missing"]]:
            self.assertNotEqual(subprocess.run([BINARY, *args], capture_output=True).returncode, 0)


    def test_legacy_dump_bytes(self):
        # Captured with the unmodified fv2d entry point at afa3989.
        expected = {
            ("scalar", "triangles"): "2fff3f1e6f70ff23e14e415402abefbc2da11a2d704633cc15d9c4d569d550b1",
            ("scalar", "patch"): "0ce858115770da1ff8033de074a02088975558eadaf2770bdcbf2372a3adba1d",
            ("euler", "triangles"): "7e8d4db1819426498f173c1175a88ecc110347417fd6f31f415b75566894cee9",
            ("euler", "patch"): "b4972d45fa7bc7c64aed976ef3a581b8d041d17e216cd88c06da353a78b5b04f",
        }
        for (model, mesh), digest in expected.items():
            output = subprocess.check_output([BINARY, "--model", model, "--mesh", mesh, "--dump"])
            self.assertEqual(hashlib.sha256(output).hexdigest(), digest, (model, mesh))


class PeriodicDriver(unittest.TestCase):
    def test_periodic_runs(self):
        choices = [
            ("cartesian", 0.0, [], "first-order", None, "forward-euler"),
            ("sheared", -0.5, ["--recon", "muscl", "--time", "ssprk2"], "muscl", None, "ssprk2"),
            ("sheared", 0.5, ["--recon", "muscl", "--limiter", "bj", "--time", "ssprk3"],
             "muscl", "bj", "ssprk3"),
        ]
        for mesh, shear, opts, reconstruction, limiter, integrator in choices:
            with self.subTest(mesh=mesh, shear=shear), tempfile.TemporaryDirectory() as temp:
                path = Path(temp) / "run"
                args = ["--model", "scalar", "--mesh", mesh, "--n", "4", *opts]
                if mesh == "sheared":
                    args += ["--shear", str(shear)]
                subprocess.run([BINARY, *args, "--final-time", "0.092", "--cfl", ".3", "--output", path,
                                "--snapshot-every", "50"], check=True, capture_output=True)
                run = Run(path)
                meta = run.manifest
                self.assertEqual((meta["reconstruction"], meta["limiter"], meta["time_integrator"]),
                                 (reconstruction, limiter, integrator))
                self.assertEqual(meta["mesh"]["kind"], mesh)
                self.assertEqual(meta["mesh"]["shear"], shear)
                self.assertAlmostEqual(meta["mesh"]["edge_scale"], math.hypot(1, shear) / 4)
                self.assertEqual(meta["steps"], len(run.history) - 1)
                final = run.at_time()
                self.assertEqual(final.time, 0.092)
                cap = 0.3 / (4 * (abs(1 + shear) + 1))
                for i, row in enumerate(run.history[1:], 1):
                    self.assertAlmostEqual(float(row["dt"]), min(cap, 0.092 - run.times[i - 1]), places=15)
                    self.assertAlmostEqual(float(row["drift_u"]), 0, places=14)
                self.assertLess(float(run.history[-1]["dt"]), cap)
                reference = run.read_snapshot(path / meta["reference"], final.step)
                sinc = math.sin(math.pi / 4) / (math.pi / 4)
                for snap in [run.at_time(0), reference]:
                    for i, row in snap.state.items():
                        x, y = (i % 4 + 0.5) / 4, (i // 4 + 0.5) / 4
                        u = (1 + sinc * math.sin(math.tau * (x - (1 + shear) * snap.time))
                             + sinc / 2 * math.cos(math.tau * (y + snap.time)))
                        self.assertAlmostEqual(row["u"], u, places=14)
                        self.assertAlmostEqual(float(run.mesh[i]["x"]), x + shear * y, places=14)
                        self.assertTrue(math.isfinite(final.state[i]["u"]))

    def test_first_order_periodic_step(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "run"
            subprocess.run([BINARY, "--model", "scalar", "--mesh", "cartesian", "--n", "4",
                            "--final-time", ".01", "--output", path], check=True, capture_output=True)
            run = Run(path)
            self.assertEqual(run.manifest["steps"], 1)
            initial, final = run.snapshot(0).state, run.snapshot(1).state
            for i, state in initial.items():
                west, north = 4 * (i // 4) + (i % 4 - 1) % 4, (i + 4) % 16
                expected = state["u"] - 0.04 * (2 * state["u"] - initial[west]["u"] - initial[north]["u"])
                self.assertAlmostEqual(final[i]["u"], expected, places=14)

    def test_periodic_study(self):
        with tempfile.TemporaryDirectory() as temp, redirect_stdout(io.StringIO()):
            path = Path(temp) / "study"
            study(path, BINARY, [2, 4], "test-revision")
            data = json.loads((path / "convergence.json").read_text())
            self.assertTrue((path / "convergence.csv").is_file())
            self.assertEqual(len(data["results"]), 12)
            self.assertEqual(data["solver_sha256"], hashlib.sha256(BINARY.read_bytes()).hexdigest())
            self.assertEqual({run["revision"] for run in data["runs"]}, {"test-revision"})
            for first, second in zip(data["results"][::2], data["results"][1::2]):
                self.assertEqual(first["time"], 0.5)
                self.assertEqual(second["time"], 0.5)
                for norm in ("l1", "linf"):
                    self.assertIsNone(first[f"order_{norm}"])
                    self.assertAlmostEqual(second[f"order_{norm}"],
                                           math.log2(first[norm] / second[norm]))

    def test_reject_invalid_periodic_inputs(self):
        cart = ["--model", "scalar", "--mesh", "cartesian"]
        shear = ["--model", "scalar", "--mesh", "sheared"]
        invalid = [
            cart, cart + ["--n", "1"], cart + ["--n", "2", "--n", "3"],
            cart + ["--n", "2", "--cfl"], cart + ["--n", "2", "--unknown", "1"],
            cart + ["--n", "2", "--shear", "0"],
            cart + ["--n", "2", "--limiter", "bj"],
            cart + ["--n", "2", "--recon", "weno"],
            cart + ["--n", "2", "--time", "rk4"],
            cart + ["--n", "2", "--cfl", "0"], cart + ["--n", "2", "--cfl", "1.1"],
            cart + ["--n", "2", "--cfl", "inf"], cart + ["--n", "2", "--final-time", "-1"],
            shear + ["--n", "2"], shear + ["--n", "2", "--shear", "nan"],
            shear + ["--n", "2", "--shear", "1" + "0" * 200],
            # Both inputs and the geometry are finite, but the step cap underflows.
            shear + ["--n", "2", "--shear", "1" + "0" * 100, "--cfl", "." + "0" * 299 + "1"],
            ["--model", "euler", "--mesh", "cartesian", "--n", "2"],
        ]
        for args in invalid:
            with self.subTest(args=args):
                self.assertEqual(subprocess.run([BINARY, *args], capture_output=True).returncode, 2)


if __name__ == "__main__":
    unittest.main()
