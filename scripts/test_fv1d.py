"""Black-box checks of the FV1D driver (build fv1d first)."""
import csv
from functools import reduce
import hashlib
import json
import math
import re
from operator import add
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from fv1d_reference import replay

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
WAVE = json.loads((ROOT / "benchmarks/fv1d/euler-density-wave.json").read_text())
SCHEMES = [[], ["--muscl"]] + [
    ["--limiter", name] for name in ("none", "minmod", "mc", "superbee", "vanleer", "vanalbada")
]

EULER_TIME = ["--integrator", "fe", "--timestep", "adaptive", "--cfl", ".4", "--final-time", ".125"]
TRANSCRIPTS = ROOT / "benchmarks/fv1d"


def rows(path):
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream))


def uniform_burgers_transcript(solver):
    runs = [
        ["200", "--steps", "200", "--cfl", ".4"],
        ["1", "--steps", "0", "--cfl", ".4", "--dump"],
    ]
    for scheme in SCHEMES:
        # Fixed steps at the initial face CFL stop on stage 2 for this unlimited fixture.
        schedule = ["--final-time", ".0382"] if scheme in (["--muscl"], ["--limiter", "none"]) else ["--steps", "13"]
        runs.append(["27", *schedule, "--cfl", ".12", "--dump", *scheme])

    def sci(value):
        if value == 0:
            return "0"
        mantissa, exponent = f"{value:.12e}".split("e")
        return f"{mantissa}e{int(exponent)}"

    def total(values):
        # Lean Array.sum folds from the right.
        return reduce(add, reversed(list(values)), 0.0)

    def report(label, state, dx):
        tv = total(abs(b - a) for a, b in zip(state, state[1:] + state[:1], strict=True))
        return (f"{label}: sum*dx = {sci(total(state)*dx)}  min = {sci(min(state))}  "
                f"max = {sci(max(state))}  TV = {sci(tv)}")

    transcript = []
    words = hashlib.sha256()
    with TemporaryDirectory() as tmp:
        for i, args in enumerate(runs):
            command = ["--model", "burgers", *args]
            directory = Path(tmp) / str(i)
            stdout = subprocess.check_output([solver, *command, "--output", directory,
                                              "--snapshot-every", "200"], text=True, timeout=30)
            summary, *dump = stdout.splitlines()
            history = rows(directory / "diagnostics.csv")
            steps = int(history[-1]["step"])
            initial_csv = (directory / "snapshots/solution_000000.csv")
            final_csv = (directory / f"snapshots/solution_{steps:06d}.csv")
            initial = [float(row["u"]) for row in rows(initial_csv)]
            final = [float(row["u"]) for row in rows(final_csv)]
            dx = 1 / len(initial)
            dt = float(history[1]["dt"]) if steps else 0.0
            if "--final-time" not in args:
                for value in (dt, *initial, *final):
                    words.update(value.hex().encode() + b"\n")
            transcript.append("\n".join([
                " ".join(["$ fv1d", *command]), summary,
                f"dx = {sci(dx)}  dt = {sci(dt)}",
                report("initial", initial, dx), report("final  ", final, dx),
                f"sum drift (final - initial) * dx = {sci((total(final) - total(initial))*dx)}",
                *dump, "",
            ]))
    return "\n".join(transcript), words.hexdigest()


def output(*args):
    return subprocess.check_output([BIN / "fv1d", *args], text=True, timeout=30)


def four_cell_rusanov():
    """On this contact wave only density varies. Replay its scalar flux from the pinned initial means."""
    initial, translated = WAVE["snapshots"]
    rho = [q[0] for q in initial["exact_cell_averages"]]
    velocity = WAVE["primitive_solution"]["velocity"]
    gamma_p = WAVE["gamma"] * WAVE["primitive_solution"]["pressure"]
    dx = 1 / len(rho)
    t = initial["time"]
    while t < translated["time"]:
        speeds = [velocity + math.sqrt(gamma_p / r) for r in rho]
        dt = min(translated["time"] - t, .4 * dx / max(speeds))
        flux = []
        for i, right in enumerate(rho):
            left = rho[i-1]
            dissipation = max(speeds[i-1], speeds[i]) * (right-left)
            flux.append((velocity*(left+right) - dissipation) / 2)
        rho = [r - dt/dx*(flux[(i+1) % len(rho)] - flux[i]) for i, r in enumerate(rho)]
        t += dt
    return rho


class DriverTests(unittest.TestCase):
    def test_uniform_burgers_output(self):
        actual, words = uniform_burgers_transcript(BIN / "fv1d")
        expected = (TRANSCRIPTS / "burgers-uniform-unified.txt").read_text()
        self.assertEqual(actual, expected)
        # Timesteps and initial/final words from the positional driver at edb61fdd.
        self.assertEqual(words, "605a14edcfefcf4399e19236fce7ee0e5d1ac22fa69bf2ae8cf6b88479f9db9b")
        historical = (TRANSCRIPTS / "burgers-uniform.txt").read_text()
        for old, new in zip(historical.strip().split("\n\n"), expected.strip().split("\n\n"), strict=True):
            with self.subTest(command=old.splitlines()[0]):
                old_command, old_header, _, *old_values = old.splitlines()
                _, _, new_header, *new_values = new.splitlines()
                old_dt = float(re.search(r" dt = (\S+)", old_header)[1])
                new_dt = float(re.search(r" dt = (\S+)", new_header)[1])
                if old_command.endswith(("--muscl", "--limiter none")):
                    self.assertGreater(old_dt - new_dt, 0)
                    self.assertLess(old_dt - new_dt, 4e-5)
                    self.assertEqual(old_values[0], new_values[0])
                    for old_line, new_line in zip(old_values[1:], new_values[1:], strict=True):
                        old_numbers = old_line.split(" = ")[1:] if " = " in old_line else [old_line]
                        new_numbers = new_line.split(" = ")[1:] if " = " in new_line else [new_line]
                        for before, after in zip(old_numbers, new_numbers, strict=True):
                            self.assertAlmostEqual(float(before.split()[0]), float(after.split()[0]), delta=.01)
                    self.assertNotEqual(old_values[3:], new_values[3:])
                else:
                    self.assertEqual(old_values, new_values)
                    # The old zero-step header printed a hypothetical dt. No step was taken.
                    self.assertEqual(new_dt, 0 if "steps = 0 " in old_header else old_dt)

    def test_retired_arguments(self):
        for args, message in (
            (["27", "13"], "positional steps/cfl were retired; use --steps K --cfl NU"),
            (["27", "13", ".12"], "positional steps/cfl were retired; use --steps K --cfl NU"),
            ([], "fv1d --model burgers 200 --steps 200 --cfl 0.4"),
            (["27"], "specify --steps or --final-time"),
        ):
            with self.subTest(args=args):
                run = subprocess.run([BIN / "fv1d", "--model", "burgers", *args],
                                     text=True, capture_output=True, timeout=5)
                self.assertEqual(run.returncode, 1)
                self.assertIn(message, run.stderr)
                self.assertFalse(run.stdout)

    def test_zero_steps_dump_initial_state(self):
        for model in ("burgers", "euler"):
            with self.subTest(model=model), TemporaryDirectory() as tmp:
                directory = Path(tmp) / "zero"
                summary, *dump = output("--model", model, "4", "--steps", "0", "--dump",
                                        "--output", str(directory)).splitlines()
                self.assertIn("steps = 0  time = 0", summary)
                initial = rows(directory / "snapshots/solution_000000.csv")
                manifest = json.loads((directory / "run.json").read_text())
                self.assertEqual((manifest["steps"], manifest["final_time"]), (0, 0))
                self.assertEqual(len(rows(directory / "diagnostics.csv")), 1)
                for line, row in zip(dump, initial, strict=True):
                    for value, name in zip(line.split(), manifest["components"], strict=True):
                        self.assertAlmostEqual(float(value), float(row[name]), delta=5e-12)

    def test_burgers_widths(self):
        for scheme in SCHEMES:
            with self.subTest(scheme=scheme):
                schedule = ["--final-time", ".02"] if scheme in (["--muscl"], ["--limiter", "none"]) else ["--steps", "3"]
                args = ["4", *schedule, "--cfl", ".12", "--dump", *scheme]
                def cells(csv):
                    lines = output("--model", "burgers", *args, "--widths", csv).splitlines()
                    return list(map(float, lines[-4:]))

                uniform = map(float, output("--model", "burgers", *args).splitlines()[-4:])
                for got, ref in zip(cells(".25,.25,.25,.25"), uniform, strict=True):
                    self.assertAlmostEqual(got, ref, places=11)
                widths = [.1, .2, .3, .4]
                xs = [sum(widths[:i]) + w / 2 for i, w in enumerate(widths)]
                initial = [.5 + math.sin(math.tau * x) for x in xs]
                final = cells(".1,.2,.3,.4")
                self.assertAlmostEqual(sum(w*(a-b) for w, a, b in zip(widths, initial, final)), 0, places=11)
                self.assertGreater(max(abs(a-b) for a, b in zip(initial, final)), .01)

    def euler_case(self, widths, *mesh_args):
        n = len(widths)
        with TemporaryDirectory() as tmp:
            directory = Path(tmp) / "wave"
            header, *dump = output("--model", "euler", str(n), *EULER_TIME, *mesh_args, "--dump",
                                   "--output", str(directory)).splitlines()
            history = rows(directory / "diagnostics.csv")
            reference = rows(directory / "reference.csv")
        final_time = WAVE["snapshots"][1]["time"]
        self.assertEqual(float(header.split("time = ")[1]), final_time)
        cells = [list(map(float, line.split())) for line in dump]
        self.assertEqual(len(cells), n)
        if n == WAVE["mesh"]["cells"] and not mesh_args:
            exact = WAVE["snapshots"][1]["exact_cell_averages"]
            for cell, rho in zip(cells, four_cell_rusanov(), strict=True):
                for got, expected in zip(cell, [rho, 2*rho, 1+2*rho], strict=True):
                    self.assertAlmostEqual(got, expected, places=11)
        else:
            exact = []
            left = 0
            for w in widths:
                phase = left - 2 * final_time
                rho = 1 + (math.cos(math.tau * phase) - math.cos(math.tau * (phase+w))) / (16*w)
                exact.append([rho, 2*rho, 1+2*rho])
                left += w
        l1 = []
        for k, (component, reference_value) in enumerate(zip(WAVE["components"], WAVE["domain_integrals"])):
            with self.subTest(component=component, cells=n):
                for report in (history[0], history[-1]):
                    self.assertAlmostEqual(float(report["integral_" + component]), reference_value, places=10)
                self.assertAlmostEqual(sum(w*q[k] for w, q in zip(widths, cells)), reference_value, places=10)
                error = sum(w*abs(q[k]-r[k]) for w, q, r in zip(widths, cells, exact))
                self.assertAlmostEqual(sum(w*abs(q[k]-float(r[component])) for w, q, r in zip(widths, cells, reference, strict=True)),
                                       error, places=10)
                l1.append(error)
        return l1

    def test_density_wave(self):
        errors = self.euler_case([.25]*4)
        # On the four-cell case a stationary or reversed wave misses this threshold.
        self.assertTrue(0 < errors[0] < .24)
        fine = self.euler_case([1/32]*32)
        self.assertTrue(all(0 < f < c/3 for f, c in zip(fine, errors)))
        graded = self.euler_case([.1, .2, .3, .4], "--widths", ".1,.2,.3,.4")
        self.assertTrue(0 < graded[0] < .2)

    def test_reconstruction_matrix(self):
        uniform = [.125]*8
        graded = [w/16 for w in (1, 3, 2, 4, 1, 1, 2, 2)]
        for model in ("burgers", "euler"):
            time_args = ["--steps", "2", "--cfl", ".12"] if model == "burgers" else EULER_TIME
            for method, flags in [("first", []), ("muscl", ["--limiter", "minmod"]), ("weno", ["--weno"])]:
                uniform_dump = None
                for mesh, widths in [("implicit", uniform), ("explicit", uniform), ("graded", graded)]:
                    with self.subTest(model=model, method=method, mesh=mesh):
                        mesh_args = [] if mesh == "implicit" else ["--widths", ",".join(map(str, widths))]
                        lines = output("--model", model, "8", *time_args, *flags, *mesh_args, "--dump").splitlines()
                        if model == "euler":
                            steps = {"first": 19, "muscl": 19, "weno": 20}[method] if mesh == "graded" else 10
                            summary = next(line for line in lines if line.startswith("euler Rusanov"))
                            self.assertIn(f"steps = {steps}  time = ", summary)
                            self.assertEqual(float(summary.split("time = ")[1]), .125)
                        cells = [list(map(float, row.split())) for row in lines[-8:]]
                        initial, expected = replay(model, widths, method)
                        for q, ref in zip(cells, expected, strict=True):
                            for v, r in zip(q, ref, strict=True):
                                self.assertAlmostEqual(v, r, delta=2e-10)
                        for k in range(len(expected[0])):
                            drift = sum(w*(q[k]-u[k]) for w,q,u in zip(widths, cells, initial, strict=True))
                            self.assertAlmostEqual(drift, 0, delta=2e-11)
                        if mesh == "implicit":
                            uniform_dump = cells
                        elif mesh == "explicit":
                            for q, ref in zip(cells, uniform_dump, strict=True):
                                for v, r in zip(q, ref, strict=True):
                                    self.assertAlmostEqual(v, r, delta=2e-11)

    def test_reconstruction_options_and_short_periods(self):
        for model in ("burgers", "euler"):
            for n in (1, 2):
                with self.subTest(model=model, cells=n):
                    time_args = ["--steps", "2", "--cfl", ".12"] if model == "burgers" else EULER_TIME
                    cells = output("--model", model, str(n), *time_args, "--weno", "--dump").splitlines()[-n:]
                    _, ref = replay(model, [1/n]*n, "weno")
                    for row, q in zip(cells, ref, strict=True):
                        for got, expected in zip(map(float, row.split()), q, strict=True):
                            self.assertAlmostEqual(got, expected, delta=2e-10)
            for bad in (["--muscl", "--weno"], ["--limiter", "minmod", "--weno"], ["--widths", ".5,0", "--weno"]):
                with self.subTest(model=model, flags=bad):
                    result = subprocess.run([BIN/"fv1d", "--model", model, "2", *time_args, *bad], capture_output=True)
                    self.assertEqual(result.returncode, 1)
                    self.assertFalse(result.stdout)

    def test_cli_rejects_invalid_input(self):
        for model in ("burgers", "euler"):
            for csv in ("", ".5", "0,1", "-.1,1.1", "nan,1", "inf,1", "9"*400 + ",1", ".1,.2"):
                with self.subTest(model=model, csv=csv):
                    result = subprocess.run([BIN/"fv1d", "--model", model, "2", "--steps", "1", "--widths", csv],
                                            capture_output=True, text=True, timeout=5)
                    self.assertEqual(result.returncode, 1)
                    self.assertIn("width", result.stderr)
                    self.assertFalse(result.stdout)
        for args in ([], ["--model", "other"], ["--model", "burgers", "0"],
                     ["--model", "euler", "--steps", "1", "--muscl", "--weno"]):
            with self.subTest(args=args):
                self.assertEqual(subprocess.run([BIN/"fv1d", *args], capture_output=True).returncode, 1)


    def test_unified_cli_options_before_model(self):
        for model in ("burgers", "euler"):
            self.assertEqual(
                output("--steps", "1", "--cfl", ".2", "--model", model, "8"),
                output("--model", model, "8", "--steps", "1", "--cfl", ".2"),
            )


    def test_unified_cli_rejects_bad_options(self):
        for model in ("burgers", "euler"):
            for args in (
                ["--steps", "1.5"], ["--steps", "-1"],
                ["--cfl", "0", "--steps", "1"], ["--cfl", "inf", "--steps", "1"],
                ["--cfl", "1e400", "--steps", "1"], ["--final-time", "nan"],
                ["--final-time", "0"], ["--timestep", "adaptive"],
                ["--timestep", "adaptive", "--steps", "1"],
                ["--final-time", ".1", "--steps", "1"], ["--cfl", ".2"],
                ["--integrator", "rk4", "--steps", "1"], ["--timestep", "other", "--steps", "1"],
                ["--steps"], ["--cfl", "--steps", "1"], ["--steps", "1", "--steps", "2"],
                ["1", ".2", "--steps", "1"], ["--weno", "--muscl", "--steps", "1"],
            ):
                with self.subTest(model=model, args=args):
                    result = subprocess.run([BIN / "fv1d", "--model", model, "8", *args],
                                            capture_output=True, timeout=5)
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertFalse(result.stdout)


if __name__ == "__main__":
    unittest.main()
