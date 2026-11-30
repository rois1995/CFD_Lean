"""Black-box face, cell and boundary-exchange oracles for one fixture step."""
import subprocess
import unittest
from fractions import Fraction
from pathlib import Path

BINARY = Path(__file__).resolve().parents[1] / ".lake/build/bin/fv2d"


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


if __name__ == "__main__":
    unittest.main()
