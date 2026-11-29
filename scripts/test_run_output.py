"""Black-box checks for the opt-in structured driver output."""
import csv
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

BIN = Path(__file__).resolve().parents[1] / ".lake/build/bin"


def rows(path):
    with path.open(newline="") as file:
        return list(csv.DictReader(file))


class RunOutputTests(unittest.TestCase):
    def invoke(self, executable, args, path=None, every=2, revision="regression"):
        output = [] if path is None else ["--output", str(path), "--snapshot-every", str(every)]
        return subprocess.run([BIN / executable, *args, *output], text=True, capture_output=True,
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
