"""Black-box checks of the FV1D driver (build fv1d first)."""
import csv
from functools import reduce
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
CASES = ROOT / "cases"
TRANSCRIPTS = ROOT / "benchmarks/fv1d"


def scheme(reconstruction, limiter=None):
    value = {"reconstruction": reconstruction}
    if limiter is not None:
        value["limiter"] = limiter
    return value


FIRST = scheme("first-order")
WENO = scheme("weno-js5")
LIMITERS = ("none", "minmod", "mc", "superbee", "vanleer", "vanalbada")
SCHEMES = [FIRST, *(scheme("muscl", name) for name in LIMITERS)]


def case_data(model, cells, spatial=FIRST, widths=None, **time):
    source = "burgers-sine.json" if model == "burgers" else "euler-density-wave.json"
    case = json.loads((CASES / source).read_text())
    case.pop("description")
    case["mesh"]["cells"] = cells
    if widths is not None:
        case["mesh"]["grading"] = {"kind": "widths", "values": widths}
    case["scheme"] = spatial
    if model == "euler":
        # Composite sampling also matches the analytic means on the one- and two-cell controls.
        for key in ("initial_condition", "exact_solution"):
            case[key]["sampling"] = {"kind": "composite", "subcells": 4, "points": 8}
    if "steps" in time or "final_time" in time:
        case["time"].pop("steps" if model == "burgers" else "final_time")
    case["time"].update(time)
    return case


def write_case(path, case):
    path.write_text(json.dumps(case), encoding="utf-8")
    return ["--case", str(path)]


def rows(path):
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream))


def uniform_burgers_transcript(solver):
    runs = [
        ("burgers-sine.json", None, False),
        ("burgers-sine-zero.json", None, True),
        ("burgers-sine-first-order-short.json", None, True),
        ("burgers-sine-unlimited.json", None, True),
        ("burgers-sine-minmod.json", None, True),
        *(("burgers-sine-minmod.json", name, True) for name in LIMITERS[2:]),
    ]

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
    with TemporaryDirectory() as tmp:
        for i, (filename, limiter, dump_enabled) in enumerate(runs):
            source = CASES / filename
            if limiter is not None:
                case = json.loads(source.read_text())
                case["scheme"]["limiter"] = limiter
                source = Path(tmp) / f"burgers-sine-{limiter}.json"
                write_case(source, case)
            command = ["--case", str(source), *(["--dump"] if dump_enabled else [])]
            display_path = f"cases/{source.name}" if limiter is None else source.name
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
            transcript.append("\n".join([
                " ".join(["$ fv1d", "--case", display_path, *command[2:]]), summary,
                f"dx = {sci(dx)}  dt = {sci(dt)}",
                report("initial", initial, dx), report("final  ", final, dx),
                f"sum drift (final - initial) * dx = {sci((total(final) - total(initial))*dx)}",
                *dump, "",
            ]))
    return "\n".join(transcript)


def output(case, *args):
    with TemporaryDirectory() as tmp:
        source = write_case(Path(tmp) / "case.json", case) if isinstance(case, dict) else ["--case", case]
        return subprocess.check_output([BIN / "fv1d", *source, *args], text=True, timeout=30)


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
        actual = uniform_burgers_transcript(BIN / "fv1d")
        self.assertEqual(actual, (TRANSCRIPTS / "burgers-uniform-case.txt").read_text())
        old = (TRANSCRIPTS / "burgers-uniform-unified.txt").read_text().strip().split("\n\n")
        # Amendment 2 printed two spellings of unlimited MUSCL with identical numerical rows.
        self.assertEqual(old[3].splitlines()[1:], old[4].splitlines()[1:])
        del old[4]
        numbers = re.compile(r"[-+]?(?:[0-9]+(?:\.[0-9]+)?)(?:e[-+]?[0-9]+)?")
        for before, after in zip(old, actual.strip().split("\n\n"), strict=True):
            with self.subTest(case=after.splitlines()[0]):
                _, old_header, *old_rows = before.splitlines()
                _, new_header, *new_rows = after.splitlines()
                self.assertEqual(old_header.split("  time = ")[0], new_header.split("  time = ")[0])
                for a, b in zip([old_header, *old_rows], [new_header, *new_rows], strict=True):
                    for x, y in zip(numbers.findall(a), numbers.findall(b), strict=True):
                        self.assertAlmostEqual(float(x), float(y), delta=2e-12)

    def test_zero_steps_dump_initial_state(self):
        for model in ("burgers", "euler"):
            with self.subTest(model=model), TemporaryDirectory() as tmp:
                directory = Path(tmp) / "zero"
                case = case_data(model, 4, policy="fixed", steps=0) if model == "euler" else CASES / "burgers-sine-zero.json"
                lines = output(case, "--cells", "4", "--dump", "--output", str(directory)).splitlines()
                summary, dump = lines[0], lines[-4:]
                self.assertIn("steps = 0  time = 0", summary)
                initial = rows(directory / "snapshots/solution_000000.csv")
                manifest = json.loads((directory / "run.json").read_text())
                self.assertEqual((manifest["steps"], manifest["final_time"]), (0, 0))
                self.assertEqual(len(rows(directory / "diagnostics.csv")), 1)
                self.assertEqual(sorted(p.name for p in (directory / "snapshots").iterdir()),
                                 ["solution_000000.csv"])
                for line, row in zip(dump, initial, strict=True):
                    for value, name in zip(line.split(), manifest["components"], strict=True):
                        self.assertAlmostEqual(float(value), float(row[name]), delta=5e-12)

    def test_burgers_widths(self):
        for scheme in SCHEMES:
            with self.subTest(scheme=scheme):
                time = {"final_time": .02} if scheme.get("limiter") == "none" else {"steps": 3}

                def cells(widths=None):
                    lines = output(case_data("burgers", 4, scheme, widths, cfl=.12, **time), "--dump").splitlines()
                    return list(map(float, lines[-4:]))

                uniform = cells()
                for got, ref in zip(cells([.25] * 4), uniform, strict=True):
                    self.assertAlmostEqual(got, ref, places=11)
                widths = [.1, .2, .3, .4]
                xs = [sum(widths[:i]) + w / 2 for i, w in enumerate(widths)]
                initial = [.5 + math.sin(math.tau * x) for x in xs]
                final = cells(widths)
                self.assertAlmostEqual(sum(w*(a-b) for w, a, b in zip(widths, initial, final)), 0, places=11)
                self.assertGreater(max(abs(a-b) for a, b in zip(initial, final)), .01)

    def euler_case(self, widths, explicit=False):
        n = len(widths)
        with TemporaryDirectory() as tmp:
            directory = Path(tmp) / "wave"
            lines = output(case_data("euler", n, widths=widths if explicit else None),
                           "--dump", "--output", str(directory)).splitlines()
            header, dump = lines[0], lines[-n:]
            history = rows(directory / "diagnostics.csv")
            reference = rows(directory / "reference.csv")
        final_time = WAVE["snapshots"][1]["time"]
        self.assertEqual(float(header.split("time = ")[1]), final_time)
        cells = [list(map(float, line.split())) for line in dump]
        self.assertEqual(len(cells), n)
        if n == WAVE["mesh"]["cells"] and not explicit:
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
        graded = self.euler_case([.1, .2, .3, .4], explicit=True)
        self.assertTrue(0 < graded[0] < .2)

    def test_reconstruction_matrix(self):
        uniform = [.125]*8
        graded = [w/16 for w in (1, 3, 2, 4, 1, 1, 2, 2)]
        for model in ("burgers", "euler"):
            time = {"steps": 2, "cfl": .12} if model == "burgers" else {}
            for method, spatial in [("first", FIRST), ("muscl", scheme("muscl", "minmod")), ("weno", WENO)]:
                uniform_dump = None
                for mesh, widths in [("implicit", uniform), ("explicit", uniform), ("graded", graded)]:
                    with self.subTest(model=model, method=method, mesh=mesh):
                        explicit = None if mesh == "implicit" else widths
                        lines = output(case_data(model, 8, spatial, explicit, **time), "--dump").splitlines()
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

    def test_weno_on_short_periods(self):
        for model in ("burgers", "euler"):
            for n in (1, 2):
                with self.subTest(model=model, cells=n):
                    time = {"steps": 2, "cfl": .12} if model == "burgers" else {}
                    cells = output(case_data(model, n, WENO, **time), "--dump").splitlines()[-n:]
                    _, ref = replay(model, [1/n]*n, "weno")
                    for row, q in zip(cells, ref, strict=True):
                        for got, expected in zip(map(float, row.split()), q, strict=True):
                            self.assertAlmostEqual(got, expected, delta=2e-10)

    def test_uniform_barth_jespersen_equals_mc(self):
        for model in ("burgers", "euler"):
            for integrator in ("fe", "ssprk2", "ssprk3"):
                with self.subTest(model=model, integrator=integrator):
                    config = {"steps": 2, "cfl": .12, "policy": "fixed", "integrator": integrator}
                    case = case_data(model, 8, scheme("muscl", "mc"), **config)
                    reference = output(case, "--dump")
                    case["scheme"]["limiter"] = "barth-jespersen"
                    result = output(case, "--dump")
                    self.assertIn("muscl(barth-jespersen)", result)
                    self.assertEqual(result.replace("muscl(barth-jespersen)", "muscl(mc)"), reference)


if __name__ == "__main__":
    unittest.main()
