#!/usr/bin/env python3
"""Stage and exercise the frozen F7 matrix from an isolated installation."""

import argparse
import csv
from copy import deepcopy
from itertools import combinations
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
import math
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
SPEC = ROOT / "specifications"
MATRIX_PATH = SPEC / "CONTRACTS-FV-EULER-FACE-matrix.json"
MATRIX = json.loads(MATRIX_PATH.read_text())
ROWS = {row["id"]: row for row in MATRIX["rows"]}
SHARE = Path("share/cfdlean/f7")


def put_json(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def fixture(row):
    fixtures = MATRIX["fixtures"]
    data = fixtures[row["fixture"]]
    return fixtures[data["from"]] | data if "from" in data else data


def case(row):
    common = MATRIX["common_fixture"]
    data = fixture(row)
    dimension = row["dimension"]
    names = ["density", "vx", "vy", "pressure"] if dimension == 2 else ["density", "vx", "pressure"]
    expr = data.get("primitive")
    if expr is None:
        expr = [f"if {data['selector']} then {l} else {r}" for l, r in zip(data["left"], data["right"], strict=True)]
    initial = dict(zip(names, expr, strict=True))
    velocity = initial.pop("vx")
    initial["velocity"] = [velocity, initial.pop("vy")] if dimension == 2 else velocity
    initial["sampling"] = {"kind": "gauss", "points": common["gauss_points"]}
    mesh = {"cells": common["axis_cells"]}
    mesh.update({"grading": {"kind": "uniform"}} if dimension == 1 else {"kind": "periodic-2d"})
    scheme = {"reconstruction": "first-order"}
    if data.get("reconstruction") == "muscl-vanleer":
        scheme = {"reconstruction": "muscl", "limiter": "vanleer"}
    if row["policy"] is not None:
        scheme["rusanov_speed"] = row["policy"]
    return {
        "schema_version": dimension,
        "description": f"F7 frozen {row['fixture']} case",
        "model": {"name": "euler", "gamma": float(Fraction(data.get("gamma", common["gamma"])))},
        "mesh": mesh,
        "initial_condition": initial,
        "scheme": scheme,
        "time": {
            "integrator": row["integrator"],
            "policy": common["policy"],
            "cfl": float(Fraction(common["cfl"])),
            "cfl_max": float(Fraction(common["cfl_max"])),
            "final_time": float(Fraction(data["final_time"])),
        },
    }


def stage_cases(destination):
    directory = destination / SHARE
    directory.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(MATRIX_PATH, directory / "acceptance-matrix.json")
    for row in ROWS.values():
        path = destination / row["case"]
        if row["kind"] == "face-control":
            shutil.copyfile(SPEC / "fixtures" / "f07" / path.name, path)
        else:
            put_json(path, case(row))


def stage(destination, binaries):
    stage_cases(destination)
    bindir = destination / "bin"
    bindir.mkdir(exist_ok=True)
    for executable in ("fv1d", "fv2d"):
        shutil.copy2(binaries / executable, bindir / executable)


def word(x):
    return str(struct.unpack(">Q", struct.pack(">d", x))[0])


def decode(bits):
    value = struct.unpack(">d", struct.pack(">Q", int(bits)))[0]
    assert math.isfinite(value), bits
    return value


def rationals(words):
    return tuple(Fraction(decode(bits)) for bits in words)


def pressure(g, u):
    rho, mx, my, energy = u
    return (g - 1) * (energy - (mx * mx + my * my) / (2 * rho))


def physical(g, area, u):
    rho, mx, my, energy = u
    flux_mass = mx * area[0] + my * area[1]
    normal_vel = flux_mass / rho
    p = pressure(g, u)
    return flux_mass, mx * normal_vel + p * area[0], my * normal_vel + p * area[1], (energy + p) * normal_vel


def decimal(q):
    return Decimal(q.numerator) / Decimal(q.denominator)


@lru_cache(maxsize=2048)
def entropy(g, u):
    return decimal(u[0]) * (decimal(g) * decimal(u[0]).ln() - decimal(pressure(g, u)).ln())


def bar_defect(g, normal, a, l, r):
    lf, rf = physical(g, normal, l), physical(g, normal, r)
    b = tuple((x + y - (fr - fl) / a) / 2 for x, y, fl, fr in zip(l, r, lf, rf, strict=True))
    el, er = entropy(g, l), entropy(g, r)
    phi = entropy(g, b) - (el + er) / 2 + (decimal(rf[0] / r[0]) * er - decimal(lf[0] / l[0]) * el) / decimal(2 * a)
    return b, phi


def check_bounds(g, normal, a, l, r, bounds):
    bar, phi = bar_defect(g, normal, a, l, r)
    assert 0 < Fraction(bounds["density_lower"]) <= bar[0]
    assert 0 < Fraction(bounds["pressure_lower"]) <= pressure(g, bar)
    lo, hi = map(Fraction, (bounds["phi_lower"], bounds["phi_upper"]))
    assert lo <= hi <= 0
    assert decimal(lo) - Decimal("1e-68") <= phi <= decimal(hi) + Decimal("1e-68")


def wave_oracle(g, normal, left, right):
    """Solve the scalar pressure relation independently, including rarefactions."""
    gamma = decimal(g)
    states = []
    for u in (left, right):
        d, p = decimal(u[0]), decimal(pressure(g, u))
        v = decimal((u[1] * normal[0] + u[2] * normal[1]) / u[0])
        states.append((d, p, v, (gamma*p/d).sqrt()))
    (dl, pl, vl, cl), (dr, pr, vr, cr) = states
    gap = (cl + cr) * 2 / (gamma - 1) - (vr - vl)
    assert gap > 0

    def residual(p):
        total = vr - vl
        for d, pj, _, c in states:
            if p > pj:
                total += (p - pj) * (2 / ((gamma + 1) * d) / (p + (gamma - 1) / (gamma + 1) * pj)).sqrt()
            else:
                total += 2*c / (gamma - 1) * ((p / pj) ** ((gamma - 1) / (2*gamma)) - 1)
        return total

    hi = max(pl, pr)
    while residual(hi) < 0:
        hi *= 2
    lo = Decimal(0)
    for _ in range(90):
        mid = (lo + hi) / 2
        if residual(mid) < 0:
            lo = mid
        else:
            hi = mid
    p = (lo + hi) / 2
    wave = lambda pj, c: c * (1 + (gamma + 1) / (2*gamma) * max(Decimal(0), p/pj - 1)).sqrt()
    return max(abs(vl - wave(pl, cl)), abs(vr + wave(pr, cr))), gap


def check_wave_seed(g, normal, left, right, seed):
    gamma, p = decimal(g), decimal(Fraction(seed["pressure_upper"]))
    assert 1 < g <= Fraction(5, 3)
    v, shock, sounds, residual_terms = [], [], [], []
    for u in (left, right):
        d, old = decimal(u[0]), decimal(pressure(g, u))
        assert p >= old
        v.append(decimal((u[1]*normal[0] + u[2]*normal[1])/u[0]))
        sounds.append((gamma*old/d).sqrt())
        shock.append(sounds[-1] * (1+(gamma+1)/(2*gamma)*(p/old-1)).sqrt())
        residual_terms.append((p - old) * (2/((gamma+1)*d)/(p+(gamma-1)/(gamma+1)*old)).sqrt())
    scale = Decimal("1e-68") * (1 + sum(map(abs, v)) + sum(shock) + sum(residual_terms))
    assert 0 < decimal(Fraction(seed["vacuum_gap_lower"])) <= 2*sum(sounds)/(gamma-1)-(v[1]-v[0])+scale
    assert 0 <= decimal(Fraction(seed["pressure_residual_lower"])) <= sum(residual_terms)+v[1]-v[0]+scale
    assert decimal(Fraction(seed["wave_radius_upper"]))+scale >= max(abs(v[0]-shock[0]), abs(v[1]+shock[1]))


def transfers(g, area, coefficient, l, r):
    return tuple((fl + fr - coefficient * (y - x)) / 2 for fl, fr, x, y in
                 zip(physical(g, area, l), physical(g, area, r), l, r, strict=True))


def blend(left, right, a, b):
    return [tuple(a*x + b*y for x, y in zip(l, r, strict=True)) for l, r in zip(left, right, strict=True)]


def forward(state, records, dt, volume):
    accum = [[0] * 4 for _ in state]
    for i, j, flux in records:
        for component, value in enumerate(flux):
            accum[i][component] += value
            accum[j][component] -= value
    return [tuple(q - dt*f/volume for q, f in zip(u, flow, strict=True))
            for u, flow in zip(state, accum, strict=True)]


def exact_hash(states):
    contents = bytearray()
    for state in states:
        for q in state:
            contents.append(q < 0)
            for k in (abs(q.numerator), q.denominator):
                size = max(1, (k.bit_length()+7)//8)
                contents.extend(size.to_bytes(4, "little"))
                contents.extend(k.to_bytes(size, "little"))
    return hashlib.sha256(contents).hexdigest()


def endpoint_bits(g, area, left, right, dimension):
    def endpoint(u):
        a = (1.0, 0.0) if dimension == 1 else area
        return abs((u[1] * a[0] + u[2] * a[1]) / u[0]) + math.sqrt(g * pressure(g, u) / u[0]) * math.hypot(*a)
    return word(max(endpoint(left), endpoint(right)))


def initial_words(row, gamma, n):
    """Independently sample the frozen midpoint primitives and convert to conserved words."""
    data = fixture(row)
    dimension = row["dimension"]
    points = [(i+.5)/n for i in range(n)]
    result = []
    for y in points if dimension == 2 else [0]:
        for x in points:
            if "primitive" in data:
                assert data["primitive"] == ["1+cos(2*pi*x)/16", "1/8+sin(2*pi*x)/32", "1+cos(2*pi*x)/16"]
                rho = p = 1 + math.cos(2 * math.pi * x) / 16
                vx = 1/8 + math.sin(2 * math.pi * x) / 32
                vy = 0.0
            else:
                if dimension == 1:
                    assert data["selector"] == "x < 1/2"
                    use_left = x < .5
                else:
                    assert data["selector"] == "(x < 1/2 and y < 1/2) or (x >= 1/2 and y >= 1/2)"
                    use_left = (x < .5) == (y < .5)
                primitive = list(map(lambda value: float(Fraction(value)), data["left" if use_left else "right"]))
                rho, vx, *transverse, p = primitive
                vy = transverse[0] if transverse else 0.0
            mx, my = rho*vx, rho*vy
            kinetic = .5*rho*vx*vx if dimension == 1 else (mx*vx + my*vy)/2
            result.append(list(map(word, (rho, mx, my, p/(gamma-1) + kinetic))))
    return result


def native_transfer(gamma, area, coefficient, left, right, dimension):
    if dimension == 1:
        def flux(u):
            rho, mx, _, energy = u
            p = (gamma-1)*(energy-mx*mx/(2*rho))
            vx = mx/rho
            return mx, mx*vx+p, 0.0, (energy+p)*vx
    else:
        def flux(u):
            return physical(gamma, area, u)
    return [0.5*(fl+fr) - (coefficient*0.5)*(r-l)
            for fl, fr, l, r in zip(flux(left), flux(right), left, right, strict=True)]


def native_forward(inputs, transfers, factor):
    residual = [[0.0]*4 for _ in inputs]
    for owner, neighbor, flux in transfers:
        residual[owner] = [a+b for a,b in zip(residual[owner], flux, strict=True)]
        residual[neighbor] = [a-b for a,b in zip(residual[neighbor], flux, strict=True)]
    return [[word(decode(u) - factor*r) for u,r in zip(state, total, strict=True)]
            for state,total in zip(inputs, residual, strict=True)]


def study_profile(row, gamma, initial, final):
    # The study fixtures are uniform 1D grids. Profiles are in cell-centre order.
    x = [(i+.5)/len(final) for i in range(len(final))]
    field = [[float(u[0]), float(u[1]/u[0]), float(pressure(gamma, u))] for u in final]
    profile = {"x": x, "rho_velocity_pressure": field}
    if row["fixture"] == "contact":
        lo, hi = sorted((initial[0][0], initial[-1][0]))
        width = hi-lo
        profile["contact_spread_cells_05_95"] = sum(lo+width/20 < u[0] < hi-width/20 for u in final)
    if row["fixture"] == "smooth":
        def first_mode(states):
            return (2/len(x))*math.hypot(
                sum(float(u[0])*math.cos(2*math.pi*z) for u,z in zip(states,x,strict=True)),
                sum(float(u[0])*math.sin(2*math.pi*z) for u,z in zip(states,x,strict=True)))
        profile["initial_density_first_mode"] = first_mode(initial)
        profile["final_density_first_mode"] = first_mode(final)
        profile["density_first_mode_ratio"] = profile["final_density_first_mode"]/profile["initial_density_first_mode"]
    return profile


def check_report(row, manifest, executable, case_path):
    expected = row["expected"]
    dimension = row["dimension"]
    n = MATRIX["common_fixture"]["axis_cells"]
    cells = n ** dimension
    volume = Fraction(1, cells)
    config = json.loads(case_path.read_text())
    assert config == case(row), "case-fixture"
    gamma = config["model"]["gamma"]
    g = Fraction(gamma)
    expected_initial = initial_words(row, gamma, n)
    assert manifest["schema_version"] == 1 and manifest["status"] == "accepted"
    assert manifest["probe_encoding"] == "ordered-coefficient-and-outcome-v1"
    assert manifest["case_sha256"] == digest(case_path) and manifest["executable_sha256"] == digest(executable)
    assert manifest["requested_policy"] == manifest["actual_policy"] == row["policy"]
    assert manifest["guarantee"] == "exact-real-fe-and-ssprk3-face-evidence"
    assert manifest["integrator"] == ("forward-euler" if row["integrator"] == "fe" else row["integrator"])
    steps = manifest["steps"]
    assert manifest["steps_verified"] == len(steps) >= expected.get("minimum_steps", 1)
    target = Fraction(expected["target_time"])
    assert Fraction(decode(steps[-1]["time_word"])) == target
    assert abs(sum(Fraction(decode(s["dt_word"])) for s in steps) - target) <= Fraction(1, 2**50)
    rates_seen, viscosity, max_speed, max_cfl, max_width = [], 0, 0, 0, 0
    jump = None
    initial_speeds = []
    previous = None
    for number, step in enumerate(steps, 1):
        assert number == step["step"]
        dt_float = decode(step["dt_word"])
        dt = Fraction(dt_float)
        assert dt > 0
        stages = step["stages"]
        assert len(stages) == (1 if row["integrator"] == "fe" else 3)
        initial = [rationals(u) for u in stages[0]["input_words"]]
        reference_sample = number in {1, (len(steps)+1)//2, len(steps)}
        ref, native = initial, None
        if previous is None:
            assert stages[0]["input_words"] == expected_initial, "case-initial-words"
        else:
            assert stages[0]["input_words"] == previous
        for stage_i, stage in enumerate(stages):
            inputs = stage["input_words"]
            if stage_i == 1:
                assert inputs == stages[0]["forward_words"]
            if stage_i == 2:
                for got, known, source in zip(inputs, stages[1]["forward_words"], stages[0]["input_words"], strict=True):
                    assert got == [word(.75*decode(a) + .25*decode(b)) for a, b in zip(source, known, strict=True)]
            assert len(inputs) == len(stage["forward_words"]) == cells
            if reference_sample:
                assert stage["exact_step_input_sha256"] == exact_hash(ref)
            faces = stage["faces"]
            assert len(faces) == len(stage["reference_face_bounds"]) == dimension*cells
            rate_sums = [0] * cells
            closure = [[0, 0] for _ in range(cells)]
            real_transfers = []
            native_transfers = []
            for slot, (f, ref_bound) in enumerate(zip(faces, stage["reference_face_bounds"], strict=True)):
                i, j = f["owner"], f["neighbor"]
                area = rationals(f["area_words"])
                normal = tuple(map(Fraction, f["normal"]))
                length = Fraction(decode(f["measure_word"]))
                assert normal[0]**2 + normal[1]**2 == 1 and (length*normal[0], length*normal[1]) == area
                assert length == (1 if dimension == 1 else Fraction(1, n))
                axis = 0 if area[0] else 1
                assert slot == axis*cells+i and 0 <= i < cells and normal[axis] == 1
                y, x = divmod(i, n)
                expected_neighbor = y*n+(x+1)%n if axis == 0 else ((y+1)%n)*n+x
                assert j == expected_neighbor
                for d in range(2):
                    closure[i][d] += area[d]
                    closure[j][d] -= area[d]
                assert f["left_words"] == inputs[i] and f["right_words"] == inputs[j]
                assert f["precision_bits"] in ([160], [160, 320])
                l, r = rationals(inputs[i]), rationals(inputs[j])
                coefficient = Fraction(decode(f["coefficient_word"]))
                speed = Fraction(f["effective_speed"])
                assert speed > 0 and coefficient == speed*length
                check_bounds(g, normal, speed, l, r, f["bounds"])
                assert Fraction(ref_bound["density_lower"]) > 0 and Fraction(ref_bound["pressure_lower"]) > 0
                assert Fraction(ref_bound["phi_lower"]) <= Fraction(ref_bound["phi_upper"]) <= 0
                if reference_sample:
                    check_bounds(g, normal, speed, ref[i], ref[j], ref_bound)
                    real_transfers.append((i, j, transfers(g, area, coefficient, ref[i], ref[j])))
                float_transfer = native_transfer(gamma, tuple(map(decode, f["area_words"])),
                                                 decode(f["coefficient_word"]), list(map(decode, f["left_words"])),
                                                 list(map(decode, f["right_words"])), dimension)
                assert f["transfer_words"] == list(map(word, float_transfer)), "native-face-transfer"
                native_transfers.append((i, j, float_transfer))
                oracle = transfers(g, area, coefficient, l, r)
                for observed, exact in zip(rationals(f["transfer_words"]), oracle, strict=True):
                    assert abs(observed - exact) <= Fraction(1, 2**40) * (1 + abs(exact))
                if row["policy"] == "endpoints":
                    af = tuple(map(float, area))
                    lf, rf = tuple(map(float, l)), tuple(map(float, r))
                    assert f["coefficient_word"] == endpoint_bits(float(g), af, lf, rf, dimension)
                    alpha = float(coefficient)
                    legacy = [word((fl + fr) * .5 - (alpha * .5) * (y - x))
                              for fl, fr, x, y in zip(physical(float(g), af, lf), physical(float(g), af, rf), lf, rf, strict=True)]
                    assert f["transfer_words"] == legacy
                    assert f["wave_seed"] is None and not f["probes"]
                else:
                    seed = f["wave_seed"]
                    seed_speed = Fraction(decode(seed["coefficient_word"])) / length
                    assert seed_speed >= Fraction(seed["wave_radius_upper"])
                    assert Fraction(seed["vacuum_gap_lower"]) > 0
                    assert Fraction(seed["pressure_upper"]) > 0 and Fraction(seed["pressure_residual_lower"]) >= 0
                    if number == 1 and stage_i == 0:
                        check_wave_seed(g, normal, l, r, seed)
                    if row["policy"] == "wave-bound":
                        assert speed == seed_speed and not f["probes"]
                    else:
                        assert speed <= seed_speed and 1 <= len(f["probes"]) <= 25
                        best, hi = seed_speed, 4/seed_speed
                        for number_probe, (raw, outcome) in enumerate(f["probes"]):
                            reciprocal = hi if number_probe == 0 else (1/best + hi)/2
                            assert 1/seed_speed <= reciprocal <= 4/seed_speed
                            if raw is not None:
                                landed = Fraction(decode(raw))/length
                                assert landed >= 1/reciprocal
                            if outcome == "feasible":
                                assert raw is not None and 0 < landed < best
                                best = landed
                            else:
                                assert outcome in {"refused", "inconclusive", "rounding", "no-improvement"}
                                assert (raw is None) == (outcome == "rounding")
                                hi = reciprocal
                        assert speed == best
                if number == 1 and stage_i == 0:
                    initial_speeds.append([i, j, str(speed), l != r])
                    if l != r and (jump is None or normal[0] * (r[1]/r[0] - l[1]/l[0]) > 0):
                        jump = (l, r, normal, speed, f)
                rate_sums[i] += coefficient
                rate_sums[j] += coefficient
                max_width = max(max_width, Fraction(f["bounds"]["phi_upper"]) - Fraction(f["bounds"]["phi_lower"]))
                max_speed = max(max_speed, speed)
                weight = 1 if len(stages) == 1 else (Fraction(1, 6), Fraction(1, 6), Fraction(2, 3))[stage_i]
                viscosity += weight * dt * coefficient * abs(r[0]-l[0]) / 2
            assert all(a == b == 0 for a, b in closure)
            cfl = [dt * rate/(2*volume) for rate in rate_sums]
            assert list(map(Fraction, stage["exact_step_normalized_cfl"])) == cfl
            assert max(cfl) <= Fraction(1, 2)
            rate_words = stage["local_rate_words"]
            assert len(rate_words) == cells
            for raw, exact in zip(rate_words, rate_sums, strict=True):
                actual = decode(raw)
                assert abs(Fraction(actual) - exact/(2*volume)) <= Fraction(1, 2**47)*(1+exact/(2*volume))
                assert dt_float*actual <= .5
            max_cfl = max(max_cfl, max(cfl))
            if stage_i == 0:
                rates_seen.append(max(map(decode, rate_words)))
            if reference_sample:
                ref = forward(ref, real_transfers, dt, volume)
                assert stage["exact_step_forward_sha256"] == exact_hash(ref)
                if stage_i == 1:
                    ref = blend(initial, ref, Fraction(3, 4), Fraction(1, 4))
            native = native_forward(inputs, native_transfers, dt_float/float(volume))
            assert stage["forward_words"] == native, "native-fe-output"
        if len(stages) == 3:
            native = [[word((1/3)*decode(x) + (2/3)*decode(y))
                       for x, y in zip(u, v, strict=True)]
                      for u, v in zip(stages[0]["input_words"], native, strict=True)]
        if reference_sample:
            if len(stages) == 3:
                ref = blend(initial, ref, Fraction(1, 3), Fraction(2, 3))
            assert step["exact_step_output_sha256"] == exact_hash(ref)
        assert step["output_words"] == native
        previous = native
    if expected.get("must_recompute_rate_at_second_step"):
        assert len(rates_seen) > 1
        assert steps[1]["stages"][0]["input_words"] == steps[0]["output_words"]
        assert decode(steps[1]["dt_word"]) == min(.125/rates_seen[1], float(target) - decode(steps[0]["time_word"]))
    if row["id"] in {"appendix-b", "near-vacuum"}:
        l, r, normal, speed, record = jump
        radius, gap = wave_oracle(g, normal, l, r)
        if row["id"] == "appendix-b":
            assert radius > decimal(speed) and record["wave_seed"] is None
            assert Fraction(record["bounds"]["phi_upper"]) < 0
        else:
            assert gap == Decimal("0.125") and decimal(speed) >= radius and volume > 0
            assert pressure(g, l) != pressure(g, r) and record["bounds"]["evidence"].endswith(".interval")
    first = [rationals(u) for u in steps[0]["stages"][0]["input_words"]]
    last = [rationals(u) for u in steps[-1]["output_words"]]
    metrics = {
        "maximum_face_speed": float(max_speed), "stage_cfl": float(max_cfl),
        "recorded_time": float(target), "entropy_diagnostic": float(decimal(volume) * (sum(entropy(g, u) for u in last) -
                                                                                      sum(entropy(g, u) for u in first))),
        "total_variation_density": float(sum(abs(x[0]-y[0]) for x, y in zip(last, last[1:] + last[:1], strict=True))),
        "mean_density_change": float(volume * (sum(u[0] for u in last) - sum(u[0] for u in first))),
        "density_dissipation_transfer_absolute_integral": float(viscosity),
        "phi_interval_width_max": float(max_width), "initial_face_speeds": initial_speeds,
        "reference_oracle_steps": sorted({1, (len(steps)+1)//2, len(steps)}),
        "first_stop": None, "timestep_range": [min(decode(s["dt_word"]) for s in steps), max(decode(s["dt_word"]) for s in steps)],
    }
    if row["id"].startswith("study-"):
        metrics["profile"] = study_profile(row, g, first, last)
    return metrics

def mutate(row_id, path):
    if row_id == "report-byte-cap":
        with path.open("r+b") as stream:
            stream.truncate(MATRIX["limits"]["maximum_report_bytes"] + 1)
        return
    report = json.loads(path.read_text())
    step = report["steps"][0]
    faces = step["stages"][0]["faces"]
    face = faces[0]
    if row_id == "tamper-pressure":
        face["left_words"][3] = word(2*decode(face["left_words"][3]))
    elif row_id == "tamper-speed":
        face["coefficient_word"] = word(2*decode(face["coefficient_word"]))
    elif row_id == "tamper-cfl":
        step["dt_word"] = word(1.0)
    elif row_id == "tamper-orientation":
        face["owner"] = face["neighbor"]
        face["normal"] = [str(-Fraction(k)) for k in face["normal"]]
    elif row_id == "tamper-binary":
        report["executable_sha256"] = "0"*64
    elif row_id == "tamper-case":
        report["case_sha256"] = "0"*64
    elif row_id == "missing-face":
        faces.pop(0)
    else:
        raise ValueError(f"unimplemented frozen mutation {row_id}")
    put_json(path, report)


def run_row(row, install, evidence, baseline):
    row_id, kind, expected = (row[x] for x in ("id", "kind", "expected"))
    assert install.is_absolute() and not install.is_relative_to(ROOT)
    evidence.mkdir(parents=True, exist_ok=True)
    records = []
    deadline = time.monotonic() + row["wall_seconds_cap"]

    with tempfile.TemporaryDirectory(prefix=f"f7-{row_id}-") as folder:
        work = Path(folder)
        for directory in ("bin", "share"):
            (work / directory).symlink_to(install / directory, target_is_directory=True)
        (work / "runs").mkdir()

        def run(argv, suffix):
            remaining = deadline - time.monotonic()
            assert remaining > 0, "row wall-time budget exhausted"
            start = time.monotonic()
            try:
                result = subprocess.run(argv, cwd=work, text=True, capture_output=True,
                                        env={"PATH": "/usr/bin:/bin", "LEAN_NUM_THREADS": "1", "LC_ALL": "C"},
                                        timeout=remaining)
            except subprocess.TimeoutExpired as error:
                (evidence / f"{suffix}.stdout").write_bytes(error.stdout or b"")
                (evidence / f"{suffix}.stderr").write_bytes(error.stderr or b"")
                put_json(evidence / "timeout.json", {"row": row_id, "argv": argv, "phase": suffix,
                                                     "wall_seconds_cap": row["wall_seconds_cap"]})
                raise
            elapsed = time.monotonic() - start
            (evidence / f"{suffix}.stdout").write_text(result.stdout)
            (evidence / f"{suffix}.stderr").write_text(result.stderr)
            records.append({"argv": argv, "exit_code": result.returncode, "wall_seconds": elapsed})
            return result

        def response(result, code):
            assert result.returncode == code, (result.returncode, result.stdout, result.stderr)
            return json.loads(result.stdout) if result.stdout.strip() else {}

        first = run(row["commands"][0], "generate")
        report_path = work / "runs" / row_id / "f7-face-report.json"
        executable = install / row["driver"]
        case_path = install / row["case"]
        receipt = {"row": row_id, "kind": kind, "executable_sha256": digest(executable),
                   "case_sha256": digest(case_path), "commands": records}
        code = expected["exit_code"]
        if kind == "legacy":
            assert first.returncode == 0 and not report_path.exists() and baseline is not None
            argv = [str(baseline / Path(row["driver"]).name), *row["commands"][0][1:-1], "runs/baseline"]
            assert run(argv, "baseline").returncode == 0
            observed, original = report_path.parent, work / "runs/baseline"
            compared = sorted(p.relative_to(observed) for p in observed.rglob("*.csv"))
            assert compared and compared == sorted(p.relative_to(original) for p in original.rglob("*.csv"))
            assert all((observed / p).read_bytes() == (original / p).read_bytes() for p in compared)
            left = json.loads((observed / "run.json").read_text())
            right = json.loads((original / "run.json").read_text())
            assert left == right, (left.keys(), right.keys())
            receipt["historical_outputs_sha256"] = {str(p): digest(original / p) for p in compared}
            invalid = json.loads(case_path.read_text())
            invalid["initial_condition"]["density"] = "0"
            put_json(work / "invalid.json", invalid)
            new_fail = run([row["driver"], "--case", "invalid.json"], "legacy-refusal")
            old_fail = run([argv[0], "--case", "invalid.json"], "baseline-refusal")
            assert (new_fail.returncode, new_fail.stdout, new_fail.stderr) == (old_fail.returncode, old_fail.stdout, old_fail.stderr)
            assert new_fail.returncode == 1
        elif kind in {"negative", "face-control"}:
            message = response(first, code)
            for key in ("status", "reason", "guarantee"):
                if key in expected and code != 1:
                    assert message[key] == expected[key], message
            if code == 1:
                assert expected["stderr_contains"] in first.stderr
            if expected.get("bar_density_lower_positive"):
                assert Fraction(message["bar_density_lower"]) > 0 and Fraction(message["bar_pressure_lower"]) > 0
                assert Fraction(message["phi_lower"]) > Fraction(expected["phi_lower_strictly_greater_than"])
                control = json.loads(case_path.read_text())
                l, r = (rationals(control[key]) for key in ("left_words", "right_words"))
                normal = rationals(control["normal_words"])
                if row["dimension"] == 1:
                    l, r, normal = (l[0], l[1], 0, l[2]), (r[0], r[1], 0, r[2]), (*normal, 0)
                g = Fraction(decode(control["gamma_word"]))
                _, phi = bar_defect(g, normal, Fraction(decode(control["speed_word"])), l, r)
                assert phi > Decimal(1)
            if "attempt_precision_bits" in expected:
                assert message["precision_bits"] == expected["attempt_precision_bits"]
            assert not report_path.exists()
            receipt["result"] = message
        else:
            assert response(first, 0)["status"] == "accepted"
            assert report_path.stat().st_size <= MATRIX["limits"]["maximum_report_bytes"]
            receipt["report_sha256"] = digest(report_path)
            supplemental = row_id in {"tamper-speed", "missing-face"}
            original = json.loads(report_path.read_text()) if supplemental else None
            if kind == "mutation":
                mutate(row_id, report_path)
                receipt["mutated_report_sha256"] = digest(report_path)
            result = response(run(row["commands"][1], "verify"), code)
            if kind == "mutation":
                assert result["reason"] == expected["reason"] and result["guarantee"] is False
                if "status" in expected:
                    assert result["status"] == expected["status"]
                if row_id == "tamper-speed":
                    face = original["steps"][0]["stages"][0]["faces"][0]
                    face["effective_speed"] = str(2 * Fraction(face["effective_speed"]))
                    put_json(report_path, original)
                    refusal = response(run(row["commands"][1], "effective-speed-only"), 2)
                    assert refusal["reason"] == "face-speed-mismatch" and refusal["guarantee"] is False
                    receipt["effective_speed_control"] = refusal
                if row_id == "missing-face":
                    original["steps"][0]["exact_step_output_sha256"] = "0"*64
                    put_json(report_path, original)
                    refusal = response(run(row["commands"][1], "reference-output-only"), 2)
                    assert refusal["reason"] == "face-evidence-mismatch" and refusal["guarantee"] is False
                    receipt["reference_output_control"] = refusal
            else:
                assert result["verified"] is True and result["status"] == "accepted"
                manifest = json.loads(report_path.read_text())
                receipt["metrics"] = check_report(row, manifest, executable, case_path)
                if kind == "certificate":
                    shutil.copyfile(report_path, evidence / "f7-face-report.json")
                if row_id == "mild-1d-fe-endpoints":
                    initial_swap = deepcopy(manifest)
                    initial_state = initial_swap["steps"][0]["stages"][0]["input_words"]
                    initial_state[:] = [initial_state[0][:] for _ in initial_state]
                    output_swap = deepcopy(manifest)
                    first_step = output_swap["steps"][0]
                    for states in (first_step["stages"][0]["forward_words"], first_step["output_words"]):
                        states[0][0] = word(1.25)
                    rejected = []
                    for altered, reason in ((initial_swap, "case-initial-words"), (output_swap, "native-fe-output")):
                        try:
                            check_report(row, altered, executable, case_path)
                        except AssertionError as error:
                            assert error.args == (reason,), error
                            rejected.append(reason)
                        else:
                            raise AssertionError(f"independent oracle accepted {reason}")
                    receipt["independent_oracle_refusals"] = rejected
                if row_id == "mild-2d-fe-greedy":
                    first_faces = manifest["steps"][0]["stages"][0]["faces"]
                    face = next(f for f in first_faces if f["left_words"] != f["right_words"] and f["normal"] == ["1", "0"])
                    assert any(decode(f[2]) != 0 for f in (face["left_words"], face["right_words"]))
                    gamma = json.loads(case_path.read_text())["model"]["gamma"]
                    reports = []
                    for direction in (1, -1):
                        l, r = face["left_words"], face["right_words"]
                        if direction < 0:
                            l, r = r, l
                        put_json(work / "oriented.json", {"schema_version": 1, "gamma_word": word(gamma),
                                 "normal_words": [word(float(direction)), word(0.0)],
                                 "speed_word": word(float(Fraction(face["effective_speed"]))),
                                 "left_words": l, "right_words": r})
                        control = response(run([row["driver"], "--f7-face-check", "oriented.json"],
                                               f"orientation-{direction}"), 0)
                        assert control["guarantee"] is True
                        reports.append(control)
                    lo = max(Fraction(r["phi_lower"]) for r in reports)
                    hi = min(Fraction(r["phi_upper"]) for r in reports)
                    assert lo <= hi <= 0
                    receipt["reversed_face_controls"] = reports
                if row_id == "mild-1d-ssprk3-greedy":
                    assert receipt["metrics"]["stage_cfl"] > .25
                    tightened = json.loads(case_path.read_text())
                    tightened["time"]["cfl_max"] = .25
                    put_json(work / "tightened.json", tightened)
                    manifest["case_sha256"] = digest(work / "tightened.json")
                    put_json(report_path, manifest)
                    altered = response(run([row["driver"], "--case", "tightened.json",
                                            "--f7-verify", f"runs/{row_id}"], "tightened-cfl"), 2)
                    assert altered["reason"] == "stage-cfl-mismatch"
                    receipt["tightened_cfl_control"] = altered
                if row_id in {"mild-1d-fe-endpoints", "mild-2d-fe-endpoints"}:
                    for key, reason in (("output", "f7-case-snapshot-unsupported"),
                                        ("exact_solution", "f7-exact-solution-unsupported")):
                        unsupported = json.loads(case_path.read_text())
                        unsupported[key] = {"snapshot_every": 4} if key == "output" else unsupported["initial_condition"]
                        put_json(work / "unsupported.json", unsupported)
                        refusal = response(run([row["driver"], "--case", "unsupported.json",
                                                "--output", f"runs/{key}"], key), 2)
                        assert refusal["reason"] == reason
                        assert not (work / "runs" / key).exists()
                receipt["metrics"]["elapsed_verification_seconds"] = records[1]["wall_seconds"]
                assert all(key in receipt["metrics"] for key in expected.get("measure", []))
                with (report_path.parent / "diagnostics.csv").open(newline="") as stream:
                    diagnostics = list(csv.DictReader(stream))
                assert int(diagnostics[-1]["step"]) == result["steps_verified"]
            receipt["result"] = result
        assert time.monotonic() <= deadline, "row wall-time budget exhausted"
        put_json(evidence / "receipt.json", receipt)


def check_comparisons(evidence):
    paths = sorted(evidence.glob("*/receipt.json"))
    receipts = {path.parent.name: json.loads(path.read_text()) for path in paths}
    assert set(receipts) == set(ROWS), (sorted(set(ROWS) - set(receipts)), sorted(set(receipts) - set(ROWS)))
    for row_id, receipt in receipts.items():
        row = ROWS[row_id]
        assert receipt["row"] == row_id and receipt["kind"] == row["kind"]
        assert receipt["commands"][0]["argv"] == row["commands"][0]
        if len(row["commands"]) == 2:
            assert receipt["commands"][1]["argv"] == row["commands"][1]
    for pair in MATRIX["comparison_pairs"]:
        wave, greedy = (receipts[row_id]["metrics"] for row_id in pair["ids"])
        assert wave["recorded_time"] == greedy["recorded_time"]
        for left, right in zip(wave["initial_face_speeds"], greedy["initial_face_speeds"], strict=True):
            assert left[:2] == right[:2] and left[3] == right[3]
        assert any(l[3] and Fraction(r[2]) < Fraction(l[2])
                   for l, r in zip(wave["initial_face_speeds"], greedy["initial_face_speeds"], strict=True))
    assert receipts["mild-1d-fe-endpoints"]["independent_oracle_refusals"] == ["case-initial-words", "native-fe-output"]
    studies = {}
    for family in ("contact", "shock", "expansion", "smooth"):
        rows = {policy: receipts[f"study-{family}-{policy}"]["metrics"]
                for policy in ("endpoints", "wave-bound", "greedy")}
        times = {row["recorded_time"] for row in rows.values()}
        assert len(times) == 1
        profiles = {policy: row["profile"] for policy, row in rows.items()}
        x = profiles["endpoints"]["x"]
        assert x and all(p["x"] == x and len(p["rho_velocity_pressure"]) == len(x) for p in profiles.values())
        distances = {}
        for (a, pa), (b, pb) in combinations(profiles.items(), 2):
            distances[f"{a} versus {b}"] = {
                name: sum(abs(u[k]-v[k]) for u,v in
                          zip(pa["rho_velocity_pressure"], pb["rho_velocity_pressure"], strict=True))/len(x)
                for k, name in enumerate(("density", "velocity", "pressure"))
            }
        studies[family] = {"time": times.pop(), "profiles": profiles, "pairwise_cell_L1": distances}
    put_json(evidence / "study-comparisons.json", studies)
    put_json(evidence / "matrix-summary.json", receipts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--stage", type=Path)
    action.add_argument("--identify", action="store_true")
    action.add_argument("--row", choices=ROWS)
    action.add_argument("--compare", action="store_true")
    parser.add_argument("--binaries", type=Path, default=ROOT / ".lake/build/bin")
    parser.add_argument("--baseline-binaries", type=Path)
    parser.add_argument("--install", type=Path)
    parser.add_argument("--evidence", type=Path)
    args = parser.parse_args()
    assert len(ROWS) == len(MATRIX["rows"]) == 44
    assert {row["memory_mib"] for row in ROWS.values()} == {4096}
    assert {row["wall_seconds_cap"] for row in ROWS.values()} == {300}
    if args.stage:
        stage(args.stage, args.binaries)
    elif args.identify:
        print(json.dumps(list(ROWS)))
    elif args.compare:
        check_comparisons(args.evidence)
    else:
        with localcontext() as precision:
            precision.prec = 90
            run_row(ROWS[args.row], args.install.resolve(), args.evidence.resolve(), args.baseline_binaries)


if __name__ == "__main__":
    main()
