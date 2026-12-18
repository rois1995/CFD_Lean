#!/usr/bin/env python3
"""Materialize and check the frozen F8 matrix against installed drivers."""

import argparse
from copy import deepcopy
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
MATRIX_FILE = ROOT / "specifications/CONTRACTS-FV-EULER-BOUNDARY-matrix.json"
MATRIX = json.loads(MATRIX_FILE.read_text())
FIXTURES = MATRIX["fixtures"]
ROWS = {row["id"]: row for row in MATRIX["rows"]}
Q = Fraction


def json_bytes(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def put_json(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def number(value):
    return float(Q(value))


def word(value):
    return str(struct.unpack(">Q", struct.pack(">d", value))[0])


def decode(bits):
    return struct.unpack(">d", struct.pack(">Q", int(bits)))[0]


def fields(rho=None, p=None, velocity=None):
    value = {}
    if rho is not None:
        value["rho"] = rho
    if p is not None:
        value["p"] = p
    if velocity is not None:
        value.update(zip(("vx", "vy"), velocity))
    return value


def patch(name, kind, data=None, realization=None):
    result = {"name": name, "kind": kind}
    if data:
        result["fields"] = data
    if realization:
        result["realization"] = realization
    return result


def conserved(rho, velocity, p, gamma):
    velocity = tuple(velocity)
    momenta = tuple(rho*v for v in velocity)
    return (rho, *momenta, p/(gamma-1) + sum(m*v for m, v in zip(momenta, velocity))/2)


def face_inputs(row):
    dim = row["dimension"]
    key = row["fixture"]
    common = FIXTURES["face_common"]
    override = common["face_exceptions"].get(key, {})
    area = tuple(map(Q, override.get("area", common["area"][str(dim)])))
    gamma = Q(common["gamma"])
    rho = Q(override.get("rho", common["rho"]))
    p = Q(override.get("p", common["p"]))
    velocity = override.get("owner_v", override.get("v", common["velocity"].get(key)))
    if isinstance(velocity, str):
        velocity = [velocity]*dim
    velocity = tuple(map(Q, velocity))
    exterior = common["data"]
    ext_velocity = override.get("exterior_v", exterior["v"][str(dim)])
    if isinstance(ext_velocity, str):
        ext_velocity = [ext_velocity]*dim
    ext_velocity = tuple(map(Q, ext_velocity))
    ext = fields(Q(exterior["rho"]), Q(exterior["p"]), ext_velocity)
    if key in {"open-sub-out", "missing-inflow"}:
        ext = fields(p=Q(exterior["p"]))
    if key == "open-sup-out":
        ext = {}
    return gamma, area, conserved(rho, velocity, p, gamma), ext


def face_case(row):
    gamma, area, owner, exterior = face_inputs(row)
    return {"schema_version": 1, "policy": row["configuration"], "gamma_word": word(float(gamma)),
            "area_words": [word(float(x)) for x in area], "owner_words": [word(float(x)) for x in owner],
            "fields": {key: word(float(value)) for key, value in exterior.items()}}


def indexed_mesh(shape, domain, shear="0"):
    nx, ny = shape
    (xmin, xmax), (ymin, ymax) = (tuple(map(Q, span)) for span in domain)
    dx, dy = (xmax-xmin)/nx, (ymax-ymin)/ny
    shear = Q(shear)

    def xy(i, j):
        y = ymin+j*dy
        return [float(xmin+i*dx+shear*y), float(y)]

    cells = [{"volume": float(dx*dy), "vertices": [xy(i, j), xy(i+1, j), xy(i+1, j+1), xy(i, j+1)]}
             for j in range(ny) for i in range(nx)]
    az = [float(dy), float(-shear*dy)]
    bz = [0, float(dx)]
    inside = [{"owner": j*nx+i, "neighbour": j*nx+i+1, "area": az}
              for j in range(ny) for i in range(nx-1)]
    inside.extend({"owner": j*nx+i, "neighbour": (j+1)*nx+i, "area": bz}
                  for j in range(ny-1) for i in range(nx))
    edges = []
    for label, outward, count, owner, midpoint in [
        ("west", [-a for a in az], ny, lambda j: j*nx, lambda j: xy(0, j+Q(1,2))),
        ("east", az, ny, lambda j: (j+1)*nx-1, lambda j: xy(nx, j+Q(1,2))),
        ("south", [-a for a in bz], nx, lambda i: i, lambda i: xy(i+Q(1,2), 0)),
        ("north", bz, nx, lambda i: (ny-1)*nx+i, lambda i: xy(i+Q(1,2), ny)),
    ]:
        edges.extend({"name": label, "owner": owner(k), "area": outward, "center": midpoint(k)}
                     for k in range(count))
    return {"kind": "indexed-2d", "cells": cells, "faces": inside, "boundaries": edges}


def line_mesh(fixture):
    lo, hi = map(number, fixture["domain"])
    return {"kind": "bounded-1d", "left": lo, "right": hi, "cells": fixture["cells"],
            "patches": ["west", "east"]}


def channel_case(data, fixture):
    variant = FIXTURES["channel"]
    geometry = indexed_mesh(variant["cells"], variant["domain"])
    initial = variant["initial"]
    patches = deepcopy(variant["patches"])
    if fixture == "channel-switch" or fixture == "channel-inadmissible-fe":
        switch = variant["switch_control"]
        initial = switch["initial"]
        patches.update(west=switch["west"], east=deepcopy(switch["east"]))
        if fixture == "channel-inadmissible-fe":
            patches["east"]["p"] = "64"
    elif fixture in {"channel-compatible", "channel-unused-sub-out", "channel-unused-sup-out",
                      "channel-required-outlet-pressure-nonfinite", "channel-inlet-first-field-nonfinite"}:
        initial = dict(initial, rho="1")
        patches["west"].update(rho="1", p="1")
        patches["east"].update(p="1")
        nan = "sqrt(-1)"
        if fixture in {"channel-unused-sub-out", "channel-required-outlet-pressure-nonfinite", "channel-unused-sup-out"}:
            patches["east"].update(rho=nan, velocity=[nan, nan])
        if fixture in {"channel-required-outlet-pressure-nonfinite", "channel-unused-sup-out"}:
            patches["east"].update(p=nan)
        if fixture == "channel-unused-sup-out":
            initial["velocity"] = ["2", "0"]
            patches["west"]["velocity"] = ["2", "0"]
        if fixture == "channel-inlet-first-field-nonfinite":
            patches["west"].update(rho=nan, p=nan, velocity=[nan, nan])
    if fixture == "channel-duplicate-boundary":
        geometry["boundaries"].append(deepcopy(geometry["boundaries"][0]))
    elif fixture == "channel-reversed-areas":
        for face in geometry["faces"] + geometry["boundaries"]:
            face["area"] = [-x for x in face["area"]]
    else:
        assert fixture in {"channel", "channel-switch", "channel-inadmissible-fe", "channel-compatible",
                           "channel-unused-sub-out", "channel-unused-sup-out", "channel-required-outlet-pressure-nonfinite",
                           "channel-inlet-first-field-nonfinite"}, fixture
    rho = initial["rho"]
    if rho.startswith("9/8 on"):
        rho = "if x >= 7/8 and x < 9/8 then 9/8 else 1"
    data["initial_condition"] = {"fields": fields(rho, initial.get("p", initial.get("pressure")), initial["velocity"])}
    data["mesh"] = geometry
    data["model"]["gamma"] = number(variant["gamma"])
    return [patch(name, entry["kind"], fields(entry.get("rho"), entry.get("p"), entry.get("velocity")),
                  entry.get("realization")) for name, entry in patches.items()]


def oblique_case(data, fixture):
    variant = FIXTURES["oblique"]
    mode = fixture.removeprefix("oblique-")
    data["mesh"] = indexed_mesh(variant["cells"], variant["base_domain"], variant["shear"])
    speed = variant["pressure_velocity" if mode == "pressure" else "reflected_or_symmetry_velocity"]
    data["initial_condition"] = {"fields": fields(variant["initial_rho"], variant["initial_p"], speed)}
    data["model"]["gamma"] = number(variant["gamma"])
    return [patch(name, "symmetry" if mode == "symmetry" else "slip-wall",
                  realization=None if mode == "symmetry" else mode)
            for name in ("west","east","south","north")]


def tube_case(data, fixture):
    shock = fixture.startswith("moving-shock")
    key = "moving_shock_window" if shock else "sod_tube"
    variant = FIXTURES[key]
    data["model"]["gamma"] = number(variant["gamma"])
    data["mesh"] = line_mesh(variant)
    rho, vel, p = zip(variant["left"], variant["right"])
    if shock:
        left = [word(number(x)) for x in variant["reference_left_conservative"]]
        right = [word(number(x)) for x in variant["reference_right_conservative"]]
        data["initial_condition"] = {"words": [left]*(variant["cells"]//2) + [right]*(variant["cells"]//2)}
        slots = variant["wide_window_face_slots"] if fixture.endswith("large-window") else variant["window_face_slots"]
        data["measurement"] = {"kind": "euler1d-moving-shock-v1", "first_face": slots[0], "last_face": slots[1]}
    else:
        split = lambda pair: f"if x < 0 then {pair[0]} else {pair[1]}"
        data["initial_condition"] = {"fields": fields(split(rho), split(p), [split(vel)])}
    kind = "open" if shock else "far-field"
    return [patch("west", kind, fields(rho[0], p[0], [vel[0]])),
            patch("east", kind, None if shock else fields(rho[1], p[1], [vel[1]]))]


def vortex_fields(t):
    v = FIXTURES["vortex"]
    strength, gamma = v["strength"], v["gamma"]
    x = f"(x-7/4-{t})"
    r2 = f"({x}^2+y^2)"
    temp = f"(1-(({gamma})-1)*({strength})^2/(8*({gamma})*pi^2)*exp(1-{r2}))"
    rho = f"({temp}^(1/(({gamma})-1)))"
    swirl = f"(({strength})/(2*pi)*exp((1-{r2})/2))"
    return fields(rho, f"{rho}^({gamma})", [f"1-y*{swirl}", f"{x}*{swirl}"])


def vortex_case(data, fixture):
    variant = FIXTURES["vortex"]
    n = int(fixture.split("-")[1])
    data["mesh"] = indexed_mesh((n,n), variant["domain"])
    data["initial_condition"] = {"fields": vortex_fields("0")}
    data["model"]["gamma"] = number(variant["gamma"])
    data["evidence"] = "empirical"
    common = vortex_fields("t") if fixture.endswith("exact") else fields("1", "1", ["1","0"])
    return [patch(name, "far-field", common) for name in ("west","east","south","north")]


def case(row):
    config = row["configuration"]
    fixture = row["fixture"]
    data = {"schema_version": row["dimension"], "description": f"F8 frozen {fixture} case",
            "model": {"name": "euler"}, "scheme": {"reconstruction": "first-order", "flux": "rusanov"},
            "time": {"integrator": config["integrator"], "policy": "fixed", "dt": number(config["fixed_dt"]),
                     "steps": config["steps"], "cfl_max": number(MATRIX["limits"]["maximum_configured_cfl"])}}
    if fixture.startswith("channel"):
        patches = channel_case(data, fixture)
    elif fixture.startswith("oblique"):
        patches = oblique_case(data, fixture)
    elif fixture.startswith("vortex"):
        patches = vortex_case(data, fixture)
    elif fixture.startswith("moving-shock") or fixture == "sod-tube":
        patches = tube_case(data, fixture)
    else:
        raise ValueError(fixture)
    data["boundary_condition"] = {"kind": "euler-physical-v1", "patches": patches}
    return data


def stage_cases(destination):
    shutil_target = destination/"share/cfdlean/f8"
    shutil_target.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(MATRIX_FILE, shutil_target/"acceptance-matrix.json")
    for row in ROWS.values():
        target = destination/row["case"]
        if row["kind"] == "legacy":
            shutil.copyfile(ROOT/row["fixture"], target)
        else:
            put_json(target, face_case(row) if row["kind"] == "face" else case(row))


def pressure(g, u):
    rho, *momenta, energy = u
    return (g-1)*(energy-sum(m*m for m in momenta)/(2*rho))


def physical(g, area, u, p_override=None):
    rho, *momenta, energy = u
    m = sum(x*y for x,y in zip(momenta, area))
    q = m/rho
    p = pressure(g,u)
    pp = p if p_override is None else p_override
    return (m, *(x*q+pp*y for x,y in zip(momenta,area)), (energy+p)*q)


def flux_oracle(g, area, u, branch, exterior):
    rho, *momenta, _ = u
    p = pressure(g,u)
    vel = tuple(m/rho for m in momenta)
    q = sum(x*y for x,y in zip(vel,area))
    if branch in {"slip-wall-reflected","symmetry","slip-wall-pressure"}:
        if branch != "slip-wall-pressure":
            vn = float(q)/math.sqrt(float(sum(x*x for x in area)))
            p = float(p)+float(rho)*(vn*vn+(abs(vn)+math.sqrt(float(g*p/rho)))*vn)
        return (0, *(p*x for x in area), 0)
    if branch == "supersonic-outflow":
        return physical(g,area,u)
    if branch == "subsonic-outflow":
        return physical(g,area,u,exterior["p"])
    v = tuple(exterior[k] for k in ("vx","vy")[:len(area)])
    if branch == "subsonic-inflow":
        d = (q-sum(x*y for x,y in zip(v,area)))/sum(x*x for x in area)
        v = tuple(x+d*y for x,y in zip(v,area))
    out = conserved(exterior["rho"],v,exterior["p"],g)
    if branch == "far-field":
        f, h = physical(g,area,u),physical(g,area,out)
        norm = math.sqrt(float(sum(x*x for x in area)))
        speed = max(abs(float(q))+norm*math.sqrt(float(g*p/rho)),
                    abs(float(sum(x*y for x,y in zip(v,area))))+
                    norm*math.sqrt(float(g*exterior["p"]/exterior["rho"])))
        return tuple((float(a)+float(b))/2-speed*float(z-x)/2 for a,b,x,z in zip(f,h,u,out))
    return physical(g,area,out)


def check_face(row, payload):
    gamma, area, u, ext = face_inputs(row)
    expected = row["expected"]
    assert payload.get("classification",payload.get("reason")) == expected["classification"], payload
    if expected["exit_code"] != 0:
        return
    flux = flux_oracle(gamma,area,u,expected["classification"],ext)
    actual = [decode(x) for x in payload["transfer_words"]]
    tolerance = 2**-44
    assert len(actual) == len(flux) and all(abs(x-float(y)) <= tolerance*(1+abs(float(y)))
                                         for x,y in zip(actual,flux)), (actual,flux)
    if expected["classification"].startswith("slip-wall") or expected["classification"] == "symmetry":
        assert payload["transfer_words"][0] == payload["transfer_words"][-1] == "0"
        b = Q(payload["wall"]["entropy_contribution"])
        assert b == 0 if row["configuration"] == "slip-wall-pressure" else b > 0
    known = expected["independent_oracle"].get("exact_transfer", [])
    if known and all("sqrt" not in x for x in known):
        assert tuple(map(Q,known)) == flux


def includes(box, value):
    assert Q(box["lower"]) <= value <= Q(box["upper"]), (box,value)


def check_channel_switch(run):
    records = run["steps"][0]
    native = records["native"]["stages"]
    assert [native[k]["boundary"][4]["branch"] for k in (0,1,3)] == [
        "subsonic-outflow","subsonic-inflow","subsonic-outflow"]
    assert [decode(native[k]["time_word"]) for k in (0,1,3)] == [0,1/128,1/256]
    ref = records["reference"]["stages"][0]
    includes(ref["time_remainder"],Q(1,65536))
    includes(ref["patch_entropy"][1],Q(1,512))
    for k in (0,2,3):
        includes(ref["patch_entropy"][k],Q(0))
    assert Q(ref["time_remainder"]["lower"]) > 0
    state = [Q(decode(x)) for x in native[0]["output_words"][15]]
    assert state[0] == 1 and state[1] == Q(-1,64) and pressure(Q(3,2),state) == 1


def check_vortex(row, run):
    variant = FIXTURES["vortex"]
    g = number(variant["gamma"])
    strength = number(variant["strength"])
    t = float(Q(run["time_exact"]))
    assert t == 0.5
    west = []
    density = []
    volumes = list(map(decode,run["mesh"]["volumes"]))
    for v,(x,y),words in zip(volumes,run["mesh"]["centres"],run["final_words"],strict=True):
        x,y = decode(x),decode(y)
        r2 = (x-7/4-t)**2+y*y
        temp = 1-(g-1)*strength**2/(8*g*math.pi**2)*math.exp(1-r2)
        ref = temp**(1/(g-1))
        u = tuple(map(decode,words))
        density.append(v*abs(u[0]-ref))
        if x < 7/4:
            west.append((v,abs(pressure(g,u)-ref**g)))
    crossing = [stage for step in run["steps"] for stage in step["native"]["stages"]
                if "time_word" in stage and decode(stage["time_word"]) == 0.25]
    assert len(crossing) == 2 and all(len(stage["patch_transfer_words"]) == 4 for stage in crossing)
    assert run["evidence"] == "empirical" and all(step["reference"] is None for step in run["steps"])
    return {"analytic_crossing": "1/4", "density_l1":sum(density)/sum(volumes),
            "upstream_pressure_l1":sum(v*p for v,p in west)/sum(v for v,_ in west),
            "reflected_amplitude":max(p for _,p in west)}


def check_run(row, report):
    run = report["run"]
    assert report["status"] == "complete" and run["prefix"] == row["configuration"]["steps"]
    assert Q(run["time_exact"]) == Q(row["expected"]["time"])
    assert hashlib.sha256(json_bytes(run)).hexdigest() == report["trace_sha256"]
    assert run["reconstruction_used"] == "first-order" and run["boundary_policy"] == "euler-physical-v1"
    if row["kind"] == "empirical":
        return check_vortex(row,run)
    assert run["evidence"] == "per-step-real"
    min_cfl = math.inf
    for step in run["steps"]:
        native, ref = step["native"], step["reference"]
        stages = [stage for stage in native["stages"] if "boundary" in stage]
        assert [x["label"] for x in stages] == ([0] if row["configuration"]["integrator"] == "fe" else [0,1,3])
        assert all(abs(Q(x)) <= Q(1,68719476736) for x in native["ledger"]["normalized_component_defect"])
        for x in stages:
            min_cfl = min(min_cfl,decode(step["dt_word"])*max(map(decode,x["local_rate_words"])))
            for f in x["boundary"]:
                if f["branch"].startswith("slip-wall") or f["branch"] == "symmetry":
                    assert f["transfer_words"][0] == f["transfer_words"][-1] == "0"
        assert Q(ref["observed_entropy_balance"]["lower"]) <= Q(ref["certified_entropy_balance_upper"])
        assert set(s["precision_bits"] for s in ref["stages"] if "precision_bits" in s) <= {160,320}
    key = row["id"]
    if key == "channel-2d-switch":
        check_channel_switch(run)
    if key.startswith("channel-unused-"):
        fields = ["p"] if "sub" in key else []
        de = run["mesh"]["outside"]
        for step in run["steps"]:
            for stage in step["native"]["stages"]:
                if "boundary" in stage:
                    assert all([x["field"] for x in f["samples"]] == fields
                               for f,edge in zip(stage["boundary"],de) if edge["patch"] == "east")
    if key == "channel-2d-uniform":
        assert len({tuple(q) for q in run["final_words"]}) == 1
    if key == "mobile-shock-1d":
        window = run["window"]
        assert window["face_slots"] == [48,80] and window["initial_ancestors_half_open"] == [32,96]
        assert window["reference_final_front"] == "1/16"
    if key == "box-2d-reflected":
        field = FIXTURES["word_oracle"]
        face = run["steps"][0]["native"]["stages"][0]["boundary"][4]
        assert decode(face["effective_pressure_word"]).hex() == field["pressure_hex"]
        assert [decode(x).hex() for x in face["transfer_words"][1:3]] == field["momentum_hex"]
    if key in {"channel-2d-fe","channel-2d-ssprk3"}:
        assert len(set(map(tuple,run["final_words"]))) > 1
        first = run["steps"][0]["native"]["stages"][0]["boundary"]
        assert {f["branch"] for f in first} == {"subsonic-inflow","subsonic-outflow","slip-wall-pressure","slip-wall-reflected"}
        assert any(Q(x) != 0 for x in run["steps"][-1]["native"]["ledger"]["integrated_transfers_by_patch"][1])
    return {"minimum_stage_cfl":min_cfl,"time_exact":run["time_exact"]}


def mutate(row, directory):
    path = directory/"f8-trace.json"
    glyph = json.loads(path.read_text())
    run = glyph["run"]
    mutation = row["mutation"]
    stages = run["steps"][mutation["step"]]["native"]["stages"]
    stage = next(s for s in stages if s["label"] == mutation["fe_label"])
    key = row["id"]
    if key == "tamper-stage-time":
        stage["time_word"] = word(1/256)
    else:
        f = mutation["incidence"]
        boundary = stage["boundary"][f]
        if key == "tamper-wall-force":
            boundary["transfer_words"][1] = word(1/64)
        elif key == "tamper-branch":
            boundary["branch"] = "subsonic-inflow"
        else:
            owner = run["mesh"]["outside"][f]["owner"]
            rho,mx,my,energy = map(decode,stage["input_words"][owner])
            ax,ay = map(decode,run["mesh"]["outside"][f]["area_words"])
            p = decode(boundary["samples"][0]["word"])
            boundary["transfer_words"][3] = word((energy+p)*((mx*ax+my*ay)/rho))
    glyph["trace_sha256"] = hashlib.sha256(json_bytes(run)).hexdigest()
    put_json(path,glyph)


def wrong_update(row, directory):
    report = json.loads((directory/"f8-trace.json").read_text())
    run = report["run"]
    stage = run["steps"][0]["native"]["stages"][0]
    dt = Q(1,128)
    old = [Q(decode(x[3])) for x in stage["input_words"]]
    new = [Q(decode(x[3])) for x in stage["output_words"]]
    vol = list(map(lambda x: Q(decode(x)),run["mesh"]["volumes"]))
    transfers = [Q(decode(x["transfer_words"][3])) for x in stage["boundary"]]
    mutated = False
    for f in row["mutation"]["incidences"]:
        i = run["mesh"]["outside"][f]["owner"]
        u = tuple(Q(decode(x)) for x in stage["input_words"][i])
        area = tuple(Q(decode(x)) for x in run["mesh"]["outside"][f]["area_words"])
        oracle = physical(Q(3,2),area,u,Q(3,2))[-1]
        assert transfers[f] == oracle
        transfers[f] += Q(1,1024)
        new[i] -= dt/vol[i]*Q(1,1024)
        mutated |= transfers[f] != oracle
    assert sum(v*(b-a) for v,a,b in zip(vol,old,new,strict=True)) + dt*sum(transfers) == 0
    assert mutated
    return {"status":"refused","reason":"independent-boundary-energy-mismatch"}


def run_row(row, install, evidence, baseline):
    evidence.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    stop = start + row["wall_seconds_cap"]
    output = evidence/row["id"]
    output.mkdir()
    with tempfile.TemporaryDirectory(prefix="f8-installed-") as working:
        work = Path(working)
        case_path = install/row["case"]
        binary = install/"bin"/row["driver"]
        recorded = []

        def run(argv, label, expected):
            argv = [str(install/x) if x.startswith(("bin/","share/")) else
                    x.replace("{source}",str(ROOT)) for x in argv]
            remaining = stop-time.monotonic()
            assert remaining > 0, "row deadline"
            result = subprocess.run(argv,cwd=work,capture_output=True,timeout=remaining)
            (output/(label+".stdout")).write_bytes(result.stdout)
            (output/(label+".stderr")).write_bytes(result.stderr)
            recorded.append({"argv":argv,"exit_code":result.returncode})
            assert result.returncode == expected, (argv,result.stdout,result.stderr)
            return result.stdout

        generate = row["commands"][0]
        code = row["expected"]["exit_code"]
        shape = row["kind"]
        generation = run(generate,"generation", code if shape in {"face","generation-negative"} else 0)
        data = {}
        if shape == "face":
            check_face(row,json.loads(generation))
        elif shape == "generation-negative":
            payload = json.loads(generation)
            for key, value in row["expected"].items():
                if key not in {"exit_code","checks","time"}:
                    assert payload[key] == value, payload
        elif shape == "legacy":
            assert baseline is not None
            original = [str(baseline/row["driver"]),*generate[1:-1],"runs/baseline"]
            run(original,"historical",0)
            proposed = work/generate[-1]
            previous = work/"runs/baseline"
            paths = sorted(p.relative_to(proposed) for p in proposed.rglob("*.csv"))
            assert paths and paths == sorted(p.relative_to(previous) for p in previous.rglob("*.csv"))
            assert all((proposed/p).read_bytes() == (previous/p).read_bytes() for p in paths)
            data["historical_outputs_sha256"] = {str(p):digest(previous/p) for p in paths}
        else:
            destination = work/generate[-1]
            trace = destination/"f8-trace.json"
            original = json.loads(trace.read_text())
            if shape == "mutation":
                run(row["commands"][1],"mutation",0)
                data["original_trace_sha256"] = original["trace_sha256"]
                refusal = json.loads(run(row["commands"][-1],"refusal",code))
                assert refusal["reason"] == row["expected"]["reason"], refusal
            elif shape == "independent-negative":
                refusal = json.loads(run(row["commands"][-1],"independent-refusal",code))
                assert refusal["reason"] == row["expected"]["reason"]
            else:
                data.update(check_run(row,original))
                for command in row["commands"][1:]:
                    result = json.loads(run(command,"verify",0))
                    assert result["steps_verified"] == original["run"]["prefix"]
                    assert result["trace_sha256"] == original["trace_sha256"]
            shutil.copyfile(trace,output/"f8-trace.json")
            data["trace_file_sha256"] = digest(output/"f8-trace.json")
        duration = time.monotonic() - start
        assert duration <= row["wall_seconds_cap"], "row deadline"
        put_json(output/"receipt.json",{"id":row["id"],"case_sha256":digest(case_path),
            "executable_sha256":digest(binary),"wall_seconds":duration,"commands":recorded,"result":data})


def compare(evidence):
    paths = sorted(evidence.glob("*/receipt.json"))
    records = {p.parent.name:json.loads(p.read_text()) for p in paths}
    assert set(records) == set(ROWS), (sorted(set(ROWS)-set(records)), sorted(set(records)-set(ROWS)))
    binaries = {}
    for key, row in ROWS.items():
        record = records[key]
        binaries.setdefault(row["driver"], set()).add(record["executable_sha256"])
        assert record["id"] == key and record["commands"] and record["wall_seconds"] <= row["wall_seconds_cap"]
    assert all(len(hashes)==1 for hashes in binaries.values())
    put_json(evidence/"summary.json",{"rows":len(records), "results":records})
    print(f"{len(records)} installed F8 rows verified")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--identify", action="store_true")
    parser.add_argument("--stage", type=Path)
    parser.add_argument("--cases-only", type=Path)
    parser.add_argument("--binaries", type=Path, default=ROOT/".lake/build/bin")
    parser.add_argument("--row", choices=ROWS)
    parser.add_argument("--install", type=Path)
    parser.add_argument("--evidence", type=Path)
    parser.add_argument("--baseline-binaries", type=Path)
    parser.add_argument("--compare", action="store_true")
    parser.add_argument("operation", nargs="?", choices=("mutate","wrong-update"))
    parser.add_argument("row_id", nargs="?", choices=ROWS)
    parser.add_argument("directory", nargs="?", type=Path)
    args = parser.parse_args()
    if args.operation == "mutate":
        mutate(ROWS[args.row_id],args.directory)
    elif args.operation == "wrong-update":
        print(json.dumps(wrong_update(ROWS[args.row_id],args.directory)))
        return 2
    elif args.identify:
        print(json.dumps(list(ROWS)))
    elif args.stage or args.cases_only:
        destination = args.stage or args.cases_only
        stage_cases(destination)
        if args.stage:
            (destination/"bin").mkdir(exist_ok=True)
            for name in ("fv1d","fv2d"):
                shutil.copy2(args.binaries/name,destination/"bin"/name)
    elif args.row:
        run_row(ROWS[args.row],args.install.resolve(),args.evidence.resolve(),args.baseline_binaries)
    elif args.compare:
        compare(args.evidence)
    else:
        parser.error("select an operation")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
