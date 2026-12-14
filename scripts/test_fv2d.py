"""Native regressions for the fixed-mesh fixtures and periodic routes."""
from contextlib import redirect_stdout
import hashlib
import io
import json
import math
import os
import struct
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / ".lake/build/bin/fv2d"
CASES = ROOT / "cases"
sys.path.insert(0, str(ROOT / "tools"))
from periodic_convergence import study
from run_data import Run


def mean_moment(cell, degree):
    right, left = Fraction(2 * cell + 1, 2), Fraction(2 * cell - 1, 2)
    return (right**(degree + 1) - left**(degree + 1)) / (degree + 1)


def cell_average_coefficients(cells):
    """Independent exact inversion of the cell-average moment matrix."""
    count = len(cells)
    rows = [[mean_moment(cell, k) for k in range(count)] +
            [Fraction(cell == other) for other in cells] for cell in cells]
    for k in range(count):
        pivot = next(i for i in range(k, count) if rows[i][k])
        rows[k], rows[pivot] = rows[pivot], rows[k]
        rows[k] = [entry / rows[k][k] for entry in rows[k]]
        for i in range(count):
            if i != k:
                rows[i] = [a - rows[i][k] * b for a, b in zip(rows[i], rows[k])]
    return [row[count:] for row in rows]


def weno_burgers_step(initial, n, dt, epsilon):
    """One independent normal JS5 / transverse CWENO flux-quadrature step."""
    directions = ((1, 0), (0, 1))
    offsets = (range(-2, 1), range(-1, 2), range(0, 3))
    matrices = [cell_average_coefficients(js) for js in (range(-2, 3), *offsets)]

    def cell(x, y):
        return initial[(y % n) * n + x % n]

    def normal(a, b, c, d, e):
        values = ((2*a - 7*b + 11*c) / 6, (-b + 5*c + 2*d) / 6, (2*c + 5*d - e) / 6)
        smooth = (13/12*(a - 2*b + c)**2 + (a - 4*b + 3*c)**2/4,
                  13/12*(b - 2*c + d)**2 + (b - d)**2/4,
                  13/12*(c - 2*d + e)**2 + (3*c - 4*d + e)**2/4)
        weights = [ideal / (epsilon + beta)**2 for ideal, beta in zip((1, 6, 3), smooth)]
        return sum(w * v for w, v in zip(weights, values)) / sum(weights)

    def polynomial(inv, values):
        coefficients = [sum(a*b for a, b in zip(row, values)) for row in inv]
        return coefficients + [0.0] * (5 - len(coefficients))

    def beta(p):
        result = 0.0
        for _ in range(4):
            p = [i * v for i, v in enumerate(p) if i]
            result += sum(a*b*float(mean_moment(0, i+j)) for i, a in enumerate(p) for j, b in enumerate(p))
        return result

    def transverse(data):
        optimal = polynomial(matrices[0], data)
        low = [polynomial(m, data[i:i+3]) for i, m in enumerate(matrices[1:])]
        center = [2 * a - sum(b) / 3 for a, b in zip(optimal, zip(*low))]
        candidates = [center, *low]
        weights = [d / (epsilon + beta(p))**2 for d, p in zip((.5, 1/6, 1/6, 1/6), candidates)]
        return [sum(w*a for w, a in zip(weights, coefficients)) / sum(weights)
                for coefficients in zip(*candidates)]

    def flux(direction, x, y):
        dx, dy = directions[direction]
        tx, ty = directions[1 - direction]
        left, right = [], []
        for k in range(-2, 3):
            a, b = x + k*tx, y + k*ty
            left.append(normal(*(cell(a+i*dx, b+i*dy) for i in range(-2, 3))))
            right.append(normal(*(cell(a+(1-i)*dx, b+(1-i)*dy) for i in range(-2, 3))))
        left, right = transverse(left), transverse(right)
        v = math.sqrt(.6) / 2
        total = 0
        for point, weight in ((-v, 5/18), (0, 4/9), (v, 5/18)):
            l = sum(a * point**i for i, a in enumerate(left))
            r = sum(a * point**i for i, a in enumerate(right))
            total += weight * ((l*l + r*r)/4 - max(abs(l), abs(r))*(r-l)/2)
        return total

    faces = {(direction, x, y): flux(direction, x, y)
             for direction in (0, 1) for y in range(n) for x in range(n)}
    return [cell(x, y) - dt*n*(faces[0, x, y] - faces[0, (x-1)%n, y]
                               + faces[1, x, y] - faces[1, x, (y-1)%n])
            for y in range(n) for x in range(n)]


class FixedMeshDriver(unittest.TestCase):
    def check_run(self, model, mesh, expected):
        output = subprocess.check_output([BINARY, "--case", CASES / f"fixed-{model}-{mesh}.json", "--dump"], text=True)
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
        plain = subprocess.check_output([BINARY, "--case", CASES / "fixed-euler-triangles.json"])
        self.assertEqual(len(plain.splitlines()), 3)
        for args in [[], ["--model", "unknown"], ["--model", "euler", "--mesh", "missing"]]:
            self.assertNotEqual(subprocess.run([BINARY, *args], capture_output=True).returncode, 0)
        for model in ("scalar", "euler"):
            for mesh in ("triangles", "patch"):
                args = ["--model", model, "--mesh", mesh]
                variants = [args, [f"--model={model}", f"--mesh={mesh}"]]
                if mesh == "triangles":
                    variants.append(args[:2])
                for old_args in variants:
                    result = subprocess.run([BINARY, *old_args], capture_output=True, text=True)
                    self.assertEqual(result.returncode, 1)
                    self.assertIn(f"--case cases/fixed-{model}-{mesh}.json", result.stderr)
        result = subprocess.run([BINARY, "--mesh", "patch"], capture_output=True, text=True)
        self.assertEqual(result.returncode, 1)
        self.assertIn("--case cases/fixed-scalar-patch.json", result.stderr)

    def test_legacy_dump_bytes(self):
        # Captured with the unmodified fv2d entry point at afa3989.
        expected = {
            ("scalar", "triangles"): "2fff3f1e6f70ff23e14e415402abefbc2da11a2d704633cc15d9c4d569d550b1",
            ("scalar", "patch"): "0ce858115770da1ff8033de074a02088975558eadaf2770bdcbf2372a3adba1d",
            ("euler", "triangles"): "7e8d4db1819426498f173c1175a88ecc110347417fd6f31f415b75566894cee9",
            ("euler", "patch"): "b4972d45fa7bc7c64aed976ef3a581b8d041d17e216cd88c06da353a78b5b04f",
        }
        for (model, mesh), digest in expected.items():
            args = [BINARY, "--case", CASES / f"fixed-{model}-{mesh}.json"]
            output = subprocess.check_output([*args, "--dump"])
            self.assertEqual(subprocess.check_output(args), b"".join(output.splitlines(keepends=True)[:3]))
            self.assertEqual(hashlib.sha256(output).hexdigest(), digest, (model, mesh))

    def test_legacy_structured_output(self):
        baseline = json.loads((ROOT / "benchmarks/fv2d/indexed-case-output-baseline.json").read_text())
        env = os.environ | {"CFDLEAN_REVISION": baseline["CFDLEAN_REVISION"]}
        with tempfile.TemporaryDirectory() as tmp:
            for name, hashes in baseline["runs"].items():
                directory = Path(tmp) / name
                args = ["--case", str(CASES / f"fixed-{name}.json"), "--dump"]
                subprocess.run([BINARY, *args, "--output", directory], env=env, check=True, capture_output=True)
                manifest = json.loads((directory / "run.json").read_text())
                self.assertEqual(manifest.pop("arguments"), args)
                self.assertEqual(hashlib.sha256(json.dumps(manifest, sort_keys=True).encode()).hexdigest(),
                                 hashes["manifest_without_arguments"], name)
                actual = {str(p.relative_to(directory)): hashlib.sha256(p.read_bytes()).hexdigest()
                          for p in directory.rglob("*.csv")}
                self.assertEqual(actual, {k: v for k, v in hashes.items() if k != "manifest_without_arguments"})

    def test_indexed_euler_cfl_run(self):
        case = json.loads((CASES / "fixed-euler-triangles.json").read_text())
        case["time"] = {"integrator": "fe", "policy": "adaptive", "cfl": .15, "final_time": .2}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "case.json"
            source.write_text(json.dumps(case))
            subprocess.run([BINARY, "--case", source, "--output", root / "run"],
                           check=True, capture_output=True, text=True)
            run = Run(root / "run")
            self.assertEqual(run.manifest["time_integrator"], "forward-euler")
            self.assertEqual(run.times[-1], .2)
            self.assertEqual(run.manifest["steps"], 13)
            self.assertLessEqual(run.manifest["run_summary"]["max_stage_cfl"], .15 * (1 + 1e-12))
            for component in run.components:
                initial = float(run.history[0]["integral_" + component])
                final = float(run.history[-1]["integral_" + component])
                boundary = math.fsum(float(row["dt"]) * float(row["boundary_rate_" + component])
                                    for row in run.history[1:])
                self.assertAlmostEqual(final - initial + boundary, 0, delta=1e-11, msg=component)
            self.assertTrue(all(p > 0 for p in run.values(run.at_time(), "pressure").values()))

            scalar = json.loads((CASES / "fixed-scalar-triangles.json").read_text())
            scalar["time"] = dict(case["time"])
            case["time"]["dt"] = .01
            for invalid, diagnostic in [(scalar, b"CFL-controlled indexed runs require Euler"),
                                        (case, b"$.time.dt")]:
                source.write_text(json.dumps(invalid))
                result = subprocess.run([BINARY, "--case", source], capture_output=True)
                self.assertEqual(result.returncode, 1)
                self.assertIn(diagnostic, result.stderr)

    def test_indexed_steps_and_schema_errors(self):
        case = json.loads((CASES / "fixed-scalar-triangles.json").read_text())
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "case.json"
            def solve(name, *args):
                source.write_text(json.dumps(case))
                directory = Path(tmp) / name
                result = subprocess.run([BINARY, "--case", source, "--dump", "--output", directory, *args],
                                        capture_output=True, text=True)
                return directory, result

            for steps, final in [(0, [2, 5]), (2, [1.25, 3.11328125])]:
                case["time"]["steps"] = steps
                directory, result = solve(str(steps))
                self.assertEqual(result.returncode, 0, result.stderr)
                snapshot = Run(directory).at_time()
                self.assertEqual([snapshot.state[i]["u"] for i in range(len(final))], final)
                self.assertEqual(snapshot.time, steps / 8)

            directory, result = solve("resize", "--cells", "3")
            self.assertEqual(result.returncode, 1)
            self.assertIn("$.mesh.cells", result.stderr)
            self.assertFalse(directory.exists())
            case["mesh"]["faces"][0]["neighbour"] = 2
            directory, result = solve("invalid")
            self.assertEqual(result.returncode, 1)
            self.assertIn("$.mesh.faces[0].neighbour", result.stderr)
            self.assertFalse(directory.exists())

            case["schema_version"] = 1
            del case["boundary_condition"]
            directory, result = solve("version")
            self.assertEqual(result.returncode, 1)
            self.assertIn("$.schema_version: fv2d requires schema version 2", result.stderr)
            self.assertFalse(directory.exists())

    def test_indexed_euler_copy_owner_and_step_failure(self):
        case = json.loads((CASES / "fixed-euler-triangles.json").read_text())
        case["time"]["steps"] = 2
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "case.json"
            source.write_text(json.dumps(case))
            directory = Path(tmp) / "valid"
            subprocess.run([BINARY, "--case", source, "--output", directory], check=True, capture_output=True)
            run = Run(directory)
            self.assertEqual(run.at_time().time, .25)
            # Evaluate the physical boundary flux on the exact step-one owner states.
            rates = ["-5/32", "-84205/203904", "68275/101952", "393762005/649638144"]
            amounts = ["2757/256", "18639469/1631232", "-9855667/815616", "204891891499/5197105152"]
            row = run.history[2]
            for component, rate, amount in zip(run.components, rates, amounts):
                self.assertAlmostEqual(float(row[f"boundary_rate_{component}"]), float(Fraction(rate)), delta=1e-13)
                self.assertAlmostEqual(float(row[f"integral_{component}"]), float(Fraction(amount)), delta=1e-13)

            case["time"]["dt"] = 2
            source.write_text(json.dumps(case))
            directory = Path(tmp) / "stopped"
            result = subprocess.run([BINARY, "--case", source, "--output", directory],
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 1)
            self.assertIn("run stopped at step 1: invalid updated state in cell 1", result.stderr)
            self.assertTrue((directory / "snapshots/solution_000000.csv").is_file())
            self.assertFalse((directory / "run.json").exists())


BENCHMARK = CASES / "advection2d-sine-cosine.json"
STUDY_CASES = sorted(p for p in CASES.glob("advection2d-sine-cosine*.json") if not p.stem.endswith("-fe"))


def benchmark():
    return json.loads(BENCHMARK.read_text())


class PeriodicDriver(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)

    def solve(self, case, *args, name="run", code=0):
        source = self.root / f"{name}.json"
        source.write_text(json.dumps(case, allow_nan=False))
        path = self.root / name
        process = subprocess.run([BINARY, "--case", source, "--output", path, *args],
                                 text=True, capture_output=True, timeout=120)
        self.assertEqual(process.returncode, code, process.stderr)
        return path, process

    def test_periodic_runs(self):
        for shear in (0, -.5, .5):
            for method, limiter, integrator in (("first-order", None, "fe"), ("muscl", "none", "ssprk2"),
                                                  ("muscl", "barth-jespersen", "ssprk3")):
                with self.subTest(shear=shear, method=method, limiter=limiter):
                    case = benchmark()
                    case["constants"][0]["value"] = str(shear)
                    case["mesh"]["shear"] = shear
                    case["scheme"] = {"reconstruction": method} | ({"limiter": limiter} if limiter else {})
                    case["time"] |= {"integrator": integrator, "cfl": .3, "final_time": .092}
                    path, process = self.solve(case, "--cells", "4", "--snapshot-every", "50",
                                               "--dump", name=f"{shear}-{limiter}")
                    self.assertIn("L1 errors = ", process.stdout)
                    run = Run(path)
                    meta = run.manifest
                    self.assertEqual((meta["reconstruction"], meta["limiter"], meta["time_integrator"]),
                                     (method, limiter, "forward-euler" if integrator == "fe" else integrator))
                    self.assertEqual(meta["mesh"]["kind"], "periodic-2d")
                    self.assertEqual(meta["mesh"]["shear"], shear)
                    self.assertEqual(meta["case"]["overrides"], {"cells": 4, "snapshot_every": 50})
                    self.assertEqual(meta["timestep_policy"], "adaptive-clipped")
                    self.assertAlmostEqual(meta["mesh"]["edge_scale"], math.hypot(1, shear) / 4)
                    self.assertEqual(run.at_time().time, .092)
                    cap = .3 * .25 / (abs(1 + shear) + 1)
                    for i, row in enumerate(run.history[1:], 1):
                        self.assertEqual(float(row["dt"]), min(cap, .092 - run.times[i - 1]))
                        self.assertAlmostEqual(float(row["drift_u"]), 0, delta=2e-14)
                    self.assertLess(float(run.history[-1]["dt"]), cap)
                    reference = run.read_snapshot(path / meta["reference"], run.at_time().step)
                    sinc = math.sin(math.pi / 4) / (math.pi / 4)
                    for snap in (run.at_time(0), reference):
                        for i, row in snap.state.items():
                            x, y = (i % 4 + .5) / 4, (i // 4 + .5) / 4
                            u = (1 + sinc * math.sin(math.tau * (x - (1 + shear) * snap.time))
                                 + sinc / 2 * math.cos(math.tau * (y + snap.time)))
                            self.assertAlmostEqual(row["u"], u, delta=2e-14)
                            self.assertEqual(float(run.mesh[i]["x"]), x + shear * y)

    def test_euler_periodic_tableaux(self):
        case = json.loads((CASES / "euler2d-density-wave.json").read_text())
        n = 8
        vx, vy = .4, .2
        sinc = math.sin(math.pi / n) / (math.pi / n)
        finals = []

        # A constant-pressure contact reduces the exact Rusanov density flux to this scalar formula.
        def speed(left, right, velocity):
            return velocity + math.sqrt(1.4 / min(left, right))

        def adjacent(i):
            y, x = divmod(i, n)
            return y * n + (x - 1) % n, y * n + (x + 1) % n, (i - n) % (n * n), (i + n) % (n * n)

        def rate(state):
            return n / 2 * max(sum(speed(u, state[j], v) for j, v in zip(adjacent(i), (vx, vx, vy, vy)))
                               for i, u in enumerate(state))

        def fe(state, dt):
            def flux(left, right, velocity):
                return (velocity * (left + right) - speed(left, right, velocity) * (right - left)) / 2
            result = []
            for i, u in enumerate(state):
                west, east, south, north = adjacent(i)
                dx = flux(u, state[east], vx) - flux(state[west], u, vx)
                dy = flux(u, state[north], vy) - flux(state[south], u, vy)
                result.append(u - dt * n * (dx + dy))
            return result

        components = ["density", "x_momentum_density", "y_momentum_density", "total_energy_density"]
        for integrator in ("fe", "ssprk2", "ssprk3"):
            with self.subTest(integrator=integrator):
                case["time"]["integrator"] = integrator
                path, process = self.solve(case, "--cells", str(n), "--dump", name=integrator)
                run = Run(path)
                self.assertEqual(run.components, components)
                self.assertEqual(run.manifest["time_integrator"], "forward-euler" if integrator == "fe" else integrator)
                self.assertEqual(run.manifest["mesh"]["boundary"], "periodic")
                self.assertEqual(run.manifest["exact_real_refinement"], [])
                self.assertEqual(run.times[-1], .12)
                self.assertEqual(run.manifest["steps"], 16)
                self.assertLess(float(run.history[-1]["dt"]), float(run.history[-2]["dt"]))
                self.assertLess(run.manifest["run_summary"]["max_stage_cfl"], .23)
                self.assertEqual(len(next(line for line in process.stdout.splitlines()
                                          if line.startswith("L1 errors = ")).split("= ")[1].split()), 4)

                final = run.at_time()
                initial = run.snapshot(0)
                reference = run.read_snapshot(path / run.manifest["reference"], final.step)
                for sample in (initial, reference):
                    for i, density in run.values(sample, "density").items():
                        x, y = (i % n + .5) / n, (i // n + .5) / n
                        expected = (1 + .15 * sinc**2 * math.sin(math.tau * (x + y - .6 * sample.time))
                                    + .07 * sinc * math.cos(math.tau * (y - vy * sample.time)))
                        self.assertAlmostEqual(density, expected, delta=1e-10)

                predicted = list(run.values(initial, "density").values())
                for i, row in enumerate(run.history[1:]):
                    dt = float(row["dt"])
                    self.assertAlmostEqual(dt, min(.2 / rate(predicted), .12 - run.times[i]), delta=3e-15)
                    first = fe(predicted, dt)
                    if integrator == "fe":
                        predicted = first
                    else:
                        second = fe(first, dt)
                        if integrator == "ssprk2":
                            predicted = [(a + b) / 2 for a, b in zip(predicted, second)]
                        else:
                            mixed = [.75 * a + .25 * b for a, b in zip(predicted, second)]
                            predicted = [a / 3 + 2 * b / 3 for a, b in zip(predicted, fe(mixed, dt))]
                    for component in components:
                        self.assertAlmostEqual(float(row["drift_" + component]), 0, delta=5e-14)
                        self.assertEqual(float(row["boundary_rate_" + component]), 0)
                for i, density in run.values(final, "density").items():
                    self.assertAlmostEqual(density, predicted[i], delta=3e-13)
                    self.assertAlmostEqual(final.state[i]["x_momentum_density"], vx * density, delta=3e-13)
                    self.assertAlmostEqual(final.state[i]["y_momentum_density"], vy * density, delta=3e-13)
                for pressure in run.values(final, "pressure").values():
                    self.assertAlmostEqual(pressure, 1, delta=3e-13)
                finals.append(predicted)
        for first, second in zip(finals, finals[1:]):
            self.assertGreater(max(abs(a - b) for a, b in zip(first, second)), 1e-6)

    def test_periodic_euler_rejects_invalid_cases(self):
        source = CASES / "euler2d-density-wave.json"
        variants = [
            ("model", "gamma", 1, "$.model.gamma"),
            ("mesh", "shear", .1, "$.mesh.shear"),
            ("scheme", "reconstruction", "eno-3", "$.scheme.reconstruction"),
            ("initial_condition", "velocity", ["1"], "$.initial_condition.velocity"),
            ("initial_condition", "density", "-1", "$.initial_condition.density"),
            ("exact_solution", "pressure", "-1", "$.exact_solution.pressure"),
        ]
        for index, (section, field, value, diagnostic) in enumerate(variants):
            case = json.loads(source.read_text())
            case[section][field] = value
            path, process = self.solve(case, name=f"invalid-euler-{index}", code=1)
            self.assertIn(diagnostic, process.stderr)
            self.assertFalse(path.exists())

    def test_periodic_muscl_selector_matrix(self):
        limiters = ("none", "minmod", "mc", "superbee", "vanleer", "vanalbada", "barth-jespersen")
        for model, filename in (("burgers", "burgers2d-sine-bj.json"), ("euler", "euler2d-density-wave.json")):
            case = json.loads((CASES / filename).read_text())
            for limiter in limiters:
                for integrator in ("fe", "ssprk2", "ssprk3"):
                    with self.subTest(model=model, limiter=limiter, integrator=integrator):
                        case["scheme"] = {"reconstruction": "muscl", "limiter": limiter}
                        case["time"] = {"integrator": integrator, "policy": "fixed", "steps": 2, "cfl": .12}
                        path, _ = self.solve(case, "--cells", "6", name=f"{model}-{limiter}-{integrator}")
                        run = Run(path)
                        manifest = run.manifest
                        self.assertEqual((manifest["model"], manifest["reconstruction"], manifest["limiter"]),
                                         (model, "muscl", limiter))
                        self.assertEqual(manifest["time_integrator"], "forward-euler" if integrator == "fe" else integrator)
                        self.assertEqual(manifest["steps"], 2)
                        for row in run.history[1:]:
                            for component in run.components:
                                self.assertAlmostEqual(float(row["drift_" + component]), 0, delta=2e-13)
                        observable = "u" if model == "burgers" else "density"
                        initial = run.values(run.snapshot(0), observable)
                        final = run.values(run.at_time(), observable)
                        self.assertGreater(max(abs(initial[i] - final[i]) for i in initial), 1e-5)
                        if model == "euler":
                            self.assertTrue(all(p > 0 for p in run.values(run.at_time(), "pressure").values()))
                        if model == "euler" or limiter not in ("none", "barth-jespersen"):
                            self.assertEqual(manifest["exact_real_refinement"], [])

    def test_cartesian_directional_muscl_face_pairs(self):
        n = 5
        case = json.loads((CASES / "burgers2d-sine-bj.json").read_text())
        case["initial_condition"]["u"] = "1 + 0.21*sin(2*pi*x) + 0.1*cos(2*pi*(x+y))"
        case["time"] = {"integrator": "fe", "policy": "fixed", "final_time": .015, "cfl": .3}

        def slope(limiter, a, b):
            if a * b <= 0:
                return 0
            if limiter == "vanleer":
                return 2 * a * b / (a + b)
            if limiter == "vanalbada":
                return a * b * (a + b) / (a * a + b * b)
            aa, bb = abs(a), abs(b)
            magnitude = {
                "minmod": min(aa, bb),
                "mc": min(2 * aa, 2 * bb, (aa + bb) / 2),
                "superbee": max(min(2 * aa, bb), min(aa, 2 * bb)),
            }[limiter]
            return math.copysign(magnitude, a)

        for limiter in ("minmod", "mc", "superbee", "vanleer", "vanalbada"):
            with self.subTest(limiter=limiter):
                case["scheme"] = {"reconstruction": "muscl", "limiter": limiter}
                path, _ = self.solve(case, "--cells", str(n), name=f"traces-{limiter}")
                run = Run(path)
                self.assertEqual(run.manifest["steps"], 1)
                old = run.values(run.snapshot(0), "u")

                def value(x, y):
                    return old[(y % n) * n + x % n]

                def traces(x, y, dx, dy):
                    center = value(x, y)
                    inc = slope(limiter, center - value(x - dx, y - dy), value(x + dx, y + dy) - center) / 2
                    return center - inc, center + inc

                def flux(x, y, dx, dy):
                    left = traces(x, y, dx, dy)[1]
                    right = traces(x + dx, y + dy, dx, dy)[0]
                    return (left * left + right * right) / 4 - max(abs(left), abs(right)) * (right - left) / 2

                for i, current in run.values(run.at_time(), "u").items():
                    y, x = divmod(i, n)
                    residual = flux(x, y, 1, 0) - flux(x - 1, y, 1, 0) + flux(x, y, 0, 1) - flux(x, y - 1, 0, 1)
                    self.assertAlmostEqual(current, old[i] - .015 * n * residual, delta=5e-14)

    def test_periodic_weno_selector_matrix(self):
        for model, filename in (("burgers", "burgers2d-sine-bj.json"), ("euler", "euler2d-density-wave.json")):
            case = json.loads((CASES / filename).read_text())
            case["scheme"] = {"reconstruction": "weno-js5", "weno_epsilon": 1e-5}
            for integrator in ("fe", "ssprk2", "ssprk3"):
                with self.subTest(model=model, integrator=integrator):
                    case["time"] = {"integrator": integrator, "policy": "fixed", "steps": 2, "cfl": .12}
                    path, _ = self.solve(case, "--cells", "6", name=f"weno-{model}-{integrator}")
                    run = Run(path)
                    meta = run.manifest
                    self.assertEqual((meta["model"], meta["reconstruction"], meta["limiter"]), (model, "weno-js5", None))
                    self.assertEqual(meta["parameters"]["weno_epsilon"], 1e-5)
                    self.assertEqual(meta["time_integrator"], "forward-euler" if integrator == "fe" else integrator)
                    self.assertEqual(meta["steps"], 2)
                    self.assertEqual(meta["exact_real_refinement"], [])
                    for row in run.history[1:]:
                        for component in run.components:
                            self.assertAlmostEqual(float(row["drift_" + component]), 0, delta=2e-13)
                    variable = "u" if model == "burgers" else "density"
                    before, after = run.values(run.snapshot(0), variable), run.values(run.at_time(), variable)
                    self.assertGreater(max(abs(after[i] - before[i]) for i in before), 1e-5)
                    if model == "euler":
                        self.assertTrue(all(p > 0 for p in run.values(run.at_time(), "pressure").values()))

    def test_periodic_weno_integrates_the_burgers_face(self):
        case = json.loads((CASES / "burgers2d-sine-bj.json").read_text())
        case["initial_condition"]["u"] = "1 + .21*sin(2*pi*x) + .13*cos(2*pi*(x+y))"
        case["scheme"] = {"reconstruction": "weno-js5", "weno_epsilon": 1e-5}
        case["time"] = {"integrator": "fe", "policy": "fixed", "final_time": .012, "cfl": .3}
        n = 6
        path, _ = self.solve(case, "--cells", str(n))
        run = Run(path)
        self.assertEqual(run.manifest["steps"], 1)
        reference = weno_burgers_step(run.values(run.snapshot(0), "u"), n, .012, 1e-5)
        for i, current in run.values(run.at_time(), "u").items():
            self.assertAlmostEqual(current, reference[i], delta=8e-13, msg=f"cell {i}")

    def test_periodic_weno_falls_back_when_weight_denominators_underflow(self):
        case = json.loads((CASES / "burgers2d-sine-bj.json").read_text())
        case["initial_condition"] = {"sampling": {"kind": "center"}, "u": "1"}
        case["scheme"] = {"reconstruction": "weno-js5", "weno_epsilon": 1e-200}
        case["time"] = {"integrator": "fe", "policy": "fixed", "steps": 1, "cfl": .1}
        path, _ = self.solve(case, "--cells", "4")
        run = Run(path)
        self.assertEqual(list(run.values(run.at_time(), "u").values()), [1.0] * 16)

    def test_periodic_weno_euler_density_wave_refinement(self):
        case = json.loads((CASES / "euler2d-density-wave.json").read_text())
        case["scheme"] = {"reconstruction": "weno-js5"}
        case["time"] |= {"cfl": .10, "final_time": .04}
        errors = []
        for n in (8, 16):
            path, _ = self.solve(case, "--cells", str(n), "--snapshot-every", "1000", name=f"weno-wave-{n}")
            run = Run(path)
            final = run.at_time()
            reference = run.read_snapshot(path / run.manifest["reference"], final.step)
            expected = run.values(reference, "density")
            errors.append(math.fsum(abs(density - expected[i]) / n**2
                                    for i, density in run.values(final, "density").items()))
        self.assertGreater(errors[1], 0)
        self.assertLess(errors[1], errors[0] / 6, errors)

    def test_first_order_periodic_step(self):
        case = benchmark()
        case["model"]["velocity"] = [-2, .5]
        case["mesh"]["shear"] = -.5
        case["time"] |= {"integrator": "fe", "final_time": .01}
        del case["exact_solution"]
        path, _ = self.solve(case, "--cells", "4")
        run = Run(path)
        self.assertEqual(run.manifest["steps"], 1)
        self.assertIsNone(run.manifest["reference"])
        initial, final = run.snapshot(0).state, run.snapshot(1).state
        for i, state in initial.items():
            east, south = 4 * (i // 4) + (i % 4 + 1) % 4, (i - 4) % 16
            expected = state["u"] - .04 * (1.75 * (state["u"] - initial[east]["u"])
                                          + .5 * (state["u"] - initial[south]["u"]))
            self.assertAlmostEqual(final[i]["u"], expected, delta=2e-14)

    def test_periodic_study_and_baseline(self):
        baseline = json.loads((ROOT / "benchmarks/fv2d/periodic-case-baseline.json").read_text())
        for source in STUDY_CASES:
            with self.subTest(case=source.name), redirect_stdout(io.StringIO()):
                path = self.root / source.stem
                study(path, BINARY, source, [8, 16], "test-revision")
                data = json.loads((path / "convergence.json").read_text())
                self.assertTrue((path / "convergence.csv").is_file())
                self.assertEqual(len(data["results"]), 2)
                self.assertEqual(data["case"]["sha256"], hashlib.sha256(source.read_bytes()).hexdigest())
                self.assertEqual({run["revision"] for run in data["runs"]}, {"test-revision"})
                first, second = data["results"]
                self.assertEqual((first["time"], second["time"]), (.5, .5))
                for norm in ("l1", "linf"):
                    self.assertIsNone(first[f"order_{norm}"])
                    self.assertAlmostEqual(second[f"order_{norm}"], math.log2(first[norm] / second[norm]))
                for key, value in baseline[f"{second['mesh']}-16"].items():
                    self.assertEqual(data["runs"][1][key], value)

    def test_schedules_and_step_cap(self):
        case = benchmark()
        for policy, dts in [("fixed", [.09 / 3] * 3), ("adaptive", [.03125, .03125, .09 - .0625])]:
            with self.subTest(policy=policy):
                case["time"] |= {"policy": policy, "final_time": .09, "cfl_max": .25}
                path, _ = self.solve(case, "--cells", "4", name=policy)
                run = Run(path)
                self.assertEqual([float(r["dt"]) for r in run.history[1:]], dts)
                self.assertEqual(run.manifest["final_time"], .09)
                self.assertEqual(run.manifest["run_summary"]["stage_cfl_above_planned"], 0)
                self.assertEqual(run.manifest["parameters"]["cfl_max"], .25)
        del case["time"]["final_time"]
        for count in (0, 3):
            case["time"] |= {"policy": "fixed", "steps": count}
            path, _ = self.solve(case, "--cells", "4", name=f"count{count}")
            run = Run(path)
            self.assertEqual(run.manifest["steps"], count)
            self.assertEqual(run.manifest["final_time"], count * .03125)
            if count == 0:
                self.assertEqual(set(run.paths), {0})
        case["time"]["steps"] = 10**9 + 1
        path, process = self.solve(case, "--cells", "4", name="capped", code=2)
        self.assertIn("step limit", process.stderr)
        self.assertFalse(path.exists())

    def test_stage_cfl_stop(self):
        case = benchmark()
        case["model"]["velocity"] = [1.2e23, 0]
        case["time"] = {"integrator": "fe", "cfl": 1e-300, "cfl_max": 1e-300, "steps": 1}
        path, result = self.solve(case, "--cells", "2", code=2)
        self.assertIn("stage 1 cell 0: CFL stop", result.stderr)
        self.assertFalse((path / "run.json").exists())
        self.assertTrue((path / "snapshots/solution_000000.csv").is_file())

    def test_reject_retired_options_before_output(self):
        pairs = [
            ("--n", "4", "mesh.cells"), ("--shear", ".5", "mesh.shear"),
            ("--recon", "muscl", "scheme.reconstruction"), ("--limiter", "bj", "scheme.limiter"),
            ("--time", "ssprk2", "time.integrator"), ("--final-time", ".2", "time.final_time"),
            ("--cfl", ".1", "time.cfl"), ("--mesh", "cartesian", "mesh.kind"),
            ("--mesh", "sheared", "mesh.kind"),
        ]
        directory = self.root / "rejected"
        for flag, value, key in pairs:
            for spell in ([flag, value], [f"{flag}={value}"]):
                for prefix in (["--case", BENCHMARK], ["--model", "scalar"]):
                    with self.subTest(flag=spell, prefix=prefix):
                        result = subprocess.run([BINARY, *prefix, *spell, "--output", directory],
                                                capture_output=True, text=True)
                        self.assertEqual(result.returncode, 1)
                        self.assertIn(f"{flag} was retired; set {key}", result.stderr)
                        self.assertIn("docs/guides/case-files.md", result.stderr)
                        self.assertFalse(directory.exists())
        for flag in ("--e1-budget", "--e1s-budget", "--e1i-budget", "--e1i-width"):
            result = subprocess.run([BINARY, "--case", BENCHMARK, flag, "1/1", "--output", directory],
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 1)
            self.assertIn("do not support certification budgets", result.stderr)
            self.assertFalse(directory.exists())

    def test_invalid_cases_do_not_write_output(self):
        variants = [
            ("mesh", "shear", 1e200, "invalid periodic geometry"),
            ("time", "cfl_max", .1, "$.time.cfl_max"),
            ("initial_condition", "u", "1 / 0", "$.initial_condition.u"),
            ("exact_solution", "u", "1 / (t - 0.5)", "$.exact_solution.u"),
        ]
        for i, (section, key, value, message) in enumerate(variants):
            case = benchmark()
            case[section][key] = value
            path, result = self.solve(case, "--cells", "4", name=str(i), code=1)
            self.assertIn(message, result.stderr)
            self.assertFalse(path.exists())


if __name__ == "__main__":
    unittest.main()
