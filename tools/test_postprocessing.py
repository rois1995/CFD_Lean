"""Exercise the public tools against files produced by both native drivers."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
import xml.etree.ElementTree as ET

from run_data import Run

TOOLS = Path(__file__).resolve().parent
BIN = TOOLS.parent / ".lake/build/bin"


class PostprocessingTests(unittest.TestCase):
    def tool(self, name, *args):
        subprocess.run([sys.executable, TOOLS / name, *args], check=True, capture_output=True, text=True)

    def test_wave_plots_and_frames(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for n in (4, 8):
                subprocess.run([BIN / "fv1d", "--case", TOOLS.parent / "cases/euler-density-wave.json",
                                "--cells", str(n), "--output", root / str(n),
                                "--snapshot-every", "2"], check=True, capture_output=True)
            run = Run(root / "4")
            self.assertEqual(run.at_time(0).step, 0)
            self.assertEqual(run.at_time(1).time, .125)
            pressures = run.values(run.at_time(), "pressure")
            for pressure in pressures.values():
                self.assertAlmostEqual(pressure, 1, delta=1e-12)
            plot = root / "comparison.svg"
            self.tool("plot_run.py", run.path, "--compare", root / "8", "--time", "0", "--time", "0.125",
                      "--variable", "velocity", "--save", plot)
            tag = "{http://www.w3.org/2000/svg}polyline"
            self.assertEqual(len(list(ET.parse(plot).iter(tag))), 4)
            exact = root / "exact-steps.svg"
            self.tool("plot_run.py", run.path, "--step", "0", "--step", str(run.manifest["steps"]), "--save", exact)
            self.assertEqual(len(list(ET.parse(exact).iter(tag))), 2)
            missing = subprocess.run([sys.executable, TOOLS / "plot_run.py", run.path, "--step", "100000"],
                                     capture_output=True, text=True, check=False)
            self.assertEqual(missing.returncode, 2)
            self.assertIn("missing saved step(s) 100000", missing.stderr)
            self.tool("plot_run.py", run.path, "--frames", root / "frames")
            frames = list((root / "frames").glob("frame_*.svg"))
            self.assertEqual(len(frames), len(run.paths))
            self.tool("plot_run.py", run.path, "--diagnostic", "integral_density")
            self.assertIn("integral_density", (run.path / "diagnostic.svg").read_text())

            # The shared reader rejects a snapshot with geometry that differs from the mesh.
            mesh = run.path / "mesh.csv"
            lines = mesh.read_text().splitlines()
            cell = lines[1].split(",")
            cell[1] = "0.01"
            lines[1] = ",".join(cell)
            mesh.write_text("\n".join(lines) + "\n")
            with self.assertRaisesRegex(ValueError, "geometry differs"):
                Run(run.path).at_time()

    def test_triangles_vtk(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp) / "triangles"
            subprocess.run([BIN / "fv2d", "--case", TOOLS.parent / "cases/fixed-euler-triangles.json",
                            "--output", directory],
                           check=True, capture_output=True)
            self.tool("export_vtk.py", directory)
            vtk = (directory / "solution.vtk").read_text()
            self.assertIn("POINTS 4 double", vtk)
            self.assertIn("POLYGONS 2 8\n3 0 1 2\n3 0 2 3", vtk)
            self.assertIn("CELL_DATA 2", vtk)
            self.assertIn("SCALARS total_energy_density double 1\nLOOKUP_TABLE default\n12.75\n13.375", vtk)


if __name__ == "__main__":
    unittest.main()
