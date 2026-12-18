#!/usr/bin/env python3
"""Materialize and check the frozen F8 matrix against installed drivers."""

import argparse
from copy import deepcopy
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
import math
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"benchmarks/ReviewCases"))
from f7_matrix import exact_hash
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


def flux_oracle(g, area, u, branch, exterior, coefficient=None):
    rho, *momenta, _ = u
    p = pressure(g,u)
    vel = tuple(m/rho for m in momenta)
    q = sum(x*y for x,y in zip(vel,area))
    if branch in {"slip-wall-reflected","symmetry","slip-wall-pressure"}:
        if branch != "slip-wall-pressure":
            area_squared = sum(x*x for x in area)
            if coefficient is None:
                coefficient = abs(float(q)) + math.sqrt(float(area_squared*g*p/rho))
            p += rho * q * (q+coefficient)/area_squared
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
        if coefficient is None:
            norm = math.sqrt(float(sum(x*x for x in area)))
            coefficient = max(abs(float(q))+norm*math.sqrt(float(g*p/rho)),
                abs(float(sum(x*y for x,y in zip(v,area))))+norm*math.sqrt(float(g*exterior["p"]/exterior["rho"])))
        return rusanov_flux(g,area,u,out,coefficient)
    return physical(g,area,out)


def rusanov_flux(g,area,left,right,coefficient):
    return tuple((a+b-coefficient*(r-l))/2
                 for a,b,l,r in zip(physical(g,area,left),physical(g,area,right),left,right,strict=True))


def exact_words(bits):
    return tuple(Q(decode(x)) for x in bits)


def native_forward_words(mesh, model_stage, dt):
    states = model_stage["input_words"]
    net = [[0.0]*4 for _ in states]
    for geometry, face in zip(mesh["inside"],model_stage["interior"],strict=True):
        owner, neighbour = geometry["owner"], geometry["neighbour"]
        for k, transfer in enumerate(map(decode,face["transfer_words"])):
            net[owner][k] += transfer
            net[neighbour][k] -= transfer
    for geometry,face in zip(mesh["outside"],model_stage["boundary"],strict=True):
        for k,transfer in enumerate(map(decode,face["transfer_words"])):
            net[geometry["owner"]][k] += transfer
    return [[word(decode(x) - (dt/decode(volume))*flux) for x,flux in zip(u,residual,strict=True)]
            for u,volume,residual in zip(states,mesh["volumes"],net,strict=True)]


def check_branch(gamma,area,owner,policy,samples,reported):
    kind = policy["kind"]
    if kind == "open":
        normal = sum(q*a for q,a in zip(owner[1:-1],area,strict=True))/owner[0]
        area2 = sum(a*a for a in area)
        assert normal
        incoming = normal < 0
        rho, p = (samples["rho"],samples["p"]) if incoming else (owner[0],pressure(gamma,owner))
        acoustic2 = area2*gamma*p/rho
        assert normal*normal != acoustic2
        expected = ("subsonic" if normal*normal < acoustic2 else "supersonic") + ("-inflow" if incoming else "-outflow")
        if expected == "supersonic-inflow":
            prescribed = samples["vx"]*area[0]+samples["vy"]*area[1]
            assert prescribed < 0 and prescribed*prescribed > acoustic2
    elif kind == "slip-wall":
        expected = "slip-wall-pressure" if policy["realization"] == "pressure" else "slip-wall-reflected"
    else:
        expected = kind
    assert reported == expected, "boundary-regime"


def check_native_external(gamma,mesh,stage,specification):
    time = decode(stage["time_word"])
    for geometry,face in zip(mesh["outside"],stage["boundary"],strict=True):
        branch = face["branch"]
        fields = specification[geometry["patch"]].get("fields",{})
        required = (["rho","p","vx","vy"] if branch in {"subsonic-inflow","supersonic-inflow","far-field"} else
                    ["p"] if branch == "subsonic-outflow" else [])
        assert [x["field"] for x in face["samples"]] == required
        samples = {}
        for sample in face["samples"]:
            name = sample["field"]
            expression = fields.get(name,0) if name == "vy" and mesh["dimension"] == 1 else fields[name]
            expected = 1+time/32 if expression == "1+t/32" else number(expression)
            samples[name] = Q(decode(sample["word"]))
            assert float(samples[name]) == expected, "native-boundary-sample"
        owner = exact_words(stage["input_words"][geometry["owner"]])
        area = exact_words(geometry["area_words"])
        coefficient, = exact_words([face["coefficient_word"]])
        check_branch(gamma,area,owner,specification[geometry["patch"]],samples,branch)
        flux = flux_oracle(gamma,area,owner,branch,samples,coefficient)
        actual = exact_words(face["transfer_words"])
        assert all(abs(x-y) <= Q(1,2**44)*(1+abs(y)) for x,y in zip(actual,flux,strict=True)), "native-boundary-transfer"


def native_rates(mesh, stage):
    rates = [0.0]*len(mesh["volumes"])
    for edge, face in zip(mesh["inside"],stage["interior"],strict=True):
        coefficient = decode(face["coefficient_word"])
        rates[edge["owner"]] += coefficient
        rates[edge["neighbour"]] += coefficient
    for edge, face in zip(mesh["outside"],stage["boundary"],strict=True):
        rates[edge["owner"]] += decode(face["coefficient_word"])
    return [rate/(2*decode(volume)) for rate,volume in zip(rates,mesh["volumes"],strict=True)]


def check_schedule(data, run):
    time = data["time"]
    dt = time["dt"]
    exact_dt = Q(dt)
    expected_labels = [0] if time["integrator"] == "fe" else [0,1,2,3,4]
    assert run["method_requested"] == run["method_used"] == ("forward-euler" if time["integrator"] == "fe" else "ssprk3")
    assert len(run["steps"]) == time["steps"], "schedule-length"
    for index, step in enumerate(run["steps"]):
        start = index*exact_dt
        assert step["step"] == index and Q(step["start_time_exact"]) == start, "schedule-start"
        assert Q(decode(step["start_time_word"])) == start and step["dt_word"] == word(dt), "native-schedule"
        stages = step["native"]["stages"]
        assert [x["label"] for x in stages] == expected_labels
        for stage in stages:
            label = stage["label"]
            if label in {2,4}:
                assert stage["kind"] == "blend" and "boundary" not in stage
            else:
                assert "kind" not in stage and "boundary" in stage, "native-fe-kind"
                stage_time = start + {0:0,1:1,3:Q(1,2)}[label]*exact_dt
                assert Q(decode(stage["time_word"])) == stage_time, "native-stage-time"
    final = time["steps"]*exact_dt
    assert Q(run["time_exact"]) == Q(decode(run["time_word"])) == final, "schedule-end"


# Independently rounded to a finer grid than the driver's maximum of 320 bits.
AUDIT_GRID = 2**400


def audit_sum(terms, offset=0):
    lo = math.floor(offset*AUDIT_GRID)
    hi = math.ceil(offset*AUDIT_GRID)
    for coefficient, (left,right) in terms:
        if coefficient < 0:
            left, right = right, left
        lo += math.floor(coefficient*left*AUDIT_GRID)
        hi += math.ceil(coefficient*right*AUDIT_GRID)
    return Q(lo,AUDIT_GRID), Q(hi,AUDIT_GRID)


@lru_cache(maxsize=4096)
def audit_log(value):
    assert value > 0
    with localcontext() as ctx:
        ctx.prec = 140
        ctx.rounding = ROUND_FLOOR
        low = Decimal(value.numerator)/Decimal(value.denominator)
        ctx.rounding = ROUND_CEILING
        high = Decimal(value.numerator)/Decimal(value.denominator)
        # Decimal.ln rounds to nearest. Monotonicity and the adjacent decimals bound the result.
        lo = Q(low.ln().next_minus()) if low != 1 else Q(0)
        hi = Q(high.ln().next_plus()) if high != 1 else Q(0)
    return Q(math.floor(lo*AUDIT_GRID),AUDIT_GRID), Q(math.ceil(hi*AUDIT_GRID),AUDIT_GRID)


@lru_cache(maxsize=4096)
def audit_thermo(gamma, u):
    rho, mx, my, _ = u
    p = pressure(gamma,u)
    s = audit_sum(((1,audit_log(p)),(-gamma,audit_log(rho))))
    pressure_factor = (gamma-1)/p
    kinetic = (mx*mx+my*my)/(2*rho)
    constant = (gamma-pressure_factor*kinetic,pressure_factor*mx,pressure_factor*my,-pressure_factor*rho)
    return s, constant


def audit_pair(gamma, u, vector):
    s, constant = audit_thermo(gamma,u)
    return audit_sum(((-vector[0],s),),sum(a*b for a,b in zip(constant,vector,strict=True)))


def audit_eta(gamma, volumes, states):
    return audit_sum((-volume*state[0],audit_thermo(gamma,state)[0])
                     for volume,state in zip(volumes,states,strict=True))


def check_box(box, name, witness=None):
    lo, hi = Q(box["lower"]), Q(box["upper"])
    assert lo <= hi, f"entropy-interval-order:{name}"
    if witness is not None:
        assert lo <= witness[0] <= witness[1] <= hi, f"entropy-interval-state:{name}"


def check_entropy_ledger(ref, dt, weights):
    stages = [x for x in ref["stages"] if "time_remainder" in x]
    check_box(ref["observed_entropy_balance"],"observed-balance")
    for box in ref["integrated_patch_entropy"]:
        check_box(box,"integrated-patch")
    remainder = sum(w*Q(x["time_remainder"]["upper"]) for w,x in zip(weights,stages,strict=True))
    dissipation = sum(w*max(0,Q(x["interior_dissipation"]["lower"])) for w,x in zip(weights,stages,strict=True))
    assert Q(ref["remainder_upper"]) == remainder, "entropy-remainder"
    assert Q(ref["dissipation_lower"]) == dissipation, "entropy-dissipation"
    assert Q(ref["certified_entropy_balance_upper"]) == remainder - dt*dissipation, "entropy-certified-upper"
    for end, other in (("lower","upper"),("upper","lower")):
        patches = [dt*sum(w*Q(x[end]) for w,x in zip(weights,patch,strict=True))
                   for patch in zip(*(x["patch_entropy"] for x in stages),strict=True)]
        assert patches == [Q(x[end]) for x in ref["integrated_patch_entropy"]], "entropy-patch-integral"
        observed = Q(ref["entropy_at_final"][end])-Q(stages[0]["entropy_before"][other])+sum(patches)
        assert Q(ref["observed_entropy_balance"][end]) == observed, "entropy-observed-balance"


def check_exact_reference(row,run):
    gamma, = exact_words([run["gamma_word"]])
    mesh = run["mesh"]
    volumes = exact_words(mesh["volumes"])
    interior = [(f["owner"],f["neighbour"],exact_words(f["area_words"])) for f in mesh["inside"]]
    exterior = [(f["owner"],run["patches"].index(f["patch"]),exact_words(f["area_words"])) for f in mesh["outside"]]
    limit = Q(MATRIX["limits"]["maximum_configured_cfl"])
    specification = {p["name"]:p for p in case(row)["boundary_condition"]["patches"]}
    previous_output = run["initial_words"]
    for step in run["steps"]:
        dt, = exact_words([step["dt_word"]])
        t = Q(step["start_time_exact"])
        native = step["native"]["stages"]
        ref = step["reference"]
        assert native[0]["input_words"] == previous_output
        initial = [exact_words(bits) for bits in native[0]["input_words"]]
        state = initial
        native_state = native[0]["input_words"]
        def amounts(data):
            return [sum(v*q[k] for v,q in zip(volumes,data,strict=True)) for k in range(4)]
        for model_stage, reference_stage in zip(native,ref["stages"],strict=True):
            label = model_stage["label"]
            assert reference_stage["label"] == label
            if label in {2,4}:
                weight = Q(1,4) if label == 2 else Q(2,3)
                state = [tuple((1-weight)*x+weight*y for x,y in zip(u,v,strict=True))
                         for u,v in zip(initial,state,strict=True)]
                assert reference_stage["output_sha256"] == exact_hash(state)
                a, b = (3/4,1/4) if label == 2 else (1/3,2/3)
                native_state = [[word(a*decode(x)+b*decode(y)) for x,y in zip(u,v,strict=True)]
                                for u,v in zip(native[0]["input_words"],native_state,strict=True)]
                assert model_stage["output_words"] == native_state, "native-ssp-blend"
                continue
            expected_time = t + ({0:0,1:1,3:Q(1,2)}[label])*dt
            assert Q(reference_stage["time"]) == expected_time
            assert Q(decode(model_stage["time_word"])) == expected_time, "native-stage-time"
            assert model_stage["input_words"] == native_state
            check_native_external(gamma,mesh,model_stage,specification)
            actual_rates = native_rates(mesh,model_stage)
            assert model_stage["local_rate_words"] == list(map(word,actual_rates)), "native-cell-rates"
            assert float(dt)*max(actual_rates) <= float(limit), "native-cfl"
            native_state = native_forward_words(mesh,model_stage,float(dt))
            assert model_stage["output_words"] == native_state, "native-fe-output"
            if mesh["dimension"] == 1:
                assert all(decode(q[2]) == 0 for q in native_state)
                assert all(decode(f["transfer_words"][2]) == 0 for f in model_stage["boundary"])
            assert amounts(state) == list(map(Q,reference_stage["amount_before"]))
            assert reference_stage["input_sha256"] == exact_hash(state)
            assert all(q[0] > 0 and pressure(gamma,q) > 0 for q in state)
            entropy_before = audit_eta(gamma,volumes,state)
            check_box(reference_stage["entropy_before"],"stage-before",entropy_before)
            net = [[Q(0) for _ in range(4)] for _ in volumes]
            dissipation = []
            rates = [Q(0) for _ in volumes]
            patches = [[Q(0) for _ in range(4)] for _ in run["patches"]]
            for (owner, neighbour, area), face in zip(interior,model_stage["interior"],strict=True):
                coefficient, = exact_words([face["coefficient_word"]])
                l, r = state[owner], state[neighbour]
                flux = rusanov_flux(gamma,area,l,r,coefficient)
                jump = (gamma-1)*sum(a*(y-x) for a,x,y in zip(area,l[1:-1],r[1:-1],strict=True))
                dissipation.append((1,audit_sum(((1,audit_pair(gamma,l,flux)),(-1,audit_pair(gamma,r,flux))),jump)))
                for k, value in enumerate(flux):
                    net[owner][k] += value
                    net[neighbour][k] -= value
                rates[owner] += coefficient
                rates[neighbour] += coefficient
            exact_boundary = []
            patch_entropy = [[] for _ in run["patches"]]
            for (owner, patch_index, area),face in zip(exterior,model_stage["boundary"],strict=True):
                coefficient, = exact_words([face["coefficient_word"]])
                samples = {sample["field"]:Q(decode(sample["word"])) for sample in face["samples"]}
                check_branch(gamma,area,state[owner],specification[run["patches"][patch_index]],samples,face["branch"])
                flux = flux_oracle(gamma,area,state[owner],face["branch"],samples,coefficient)
                exact_boundary.append(list(flux))
                potential = (gamma-1)*sum(a*m for a,m in zip(area,state[owner][1:-1],strict=True))
                patch_entropy[patch_index].append((1,audit_sum(((1,audit_pair(gamma,state[owner],flux)),),-potential)))
                for k,value in enumerate(flux):
                    net[owner][k] += value
                    patches[patch_index][k] += value
                rates[owner] += coefficient
            assert exact_boundary == [list(map(Q,flux)) for flux in reference_stage["reference_boundary_transfers"]]
            assert patches == [list(map(Q,flux)) for flux in reference_stage["patch_transfers"]]
            rates = [rate/(2*volume) for rate,volume in zip(rates,volumes,strict=True)]
            assert rates == list(map(Q,reference_stage["local_rate"])) and dt*max(rates) <= limit
            before = state
            state = [tuple(x-dt*y/volume for x,y in zip(u,residual,strict=True))
                     for u,residual,volume in zip(before,net,volumes,strict=True)]
            entropy_after = audit_eta(gamma,volumes,state)
            check_box(reference_stage["entropy_after"],"stage-after",entropy_after)
            check_box(reference_stage["interior_dissipation"],"interior-dissipation",audit_sum(dissipation))
            for box, terms in zip(reference_stage["patch_entropy"],patch_entropy,strict=True):
                check_box(box,"patch",audit_sum(terms))
            # The Bregman remainder uses the gradient at the before state.
            remainder_terms = [(1,entropy_after),(-1,entropy_before)]
            for volume,u,v in zip(volumes,before,state,strict=True):
                delta = tuple(y-x for x,y in zip(u,v,strict=True))
                remainder_terms.append((-volume,audit_pair(gamma,u,delta)))
            remainder = audit_sum(remainder_terms)
            check_box(reference_stage["time_remainder"],"time-remainder",remainder)
            assert reference_stage["output_sha256"] == exact_hash(state)
            assert amounts(state) == list(map(Q,reference_stage["amount_after"])), "exact-amount-after"
            assert all(q[0] > 0 and pressure(gamma,q) > 0 for q in state)
        assert ref["output_sha256"] == exact_hash(state)
        check_box(ref["entropy_at_final"],"step-final",audit_eta(gamma,volumes,state))
        previous_output = native[-1]["output_words"]
    assert run["final_words"] == previous_output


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


def native_patch_integrals(run):
    patch_slots = {name: index for index, name in enumerate(run["patches"])}
    incidence_patches = [patch_slots[face["patch"]] for face in run["mesh"]["outside"]]
    accumulated = [[Q(0) for _ in range(4)] for _ in patch_slots]
    volumes = exact_words(run["mesh"]["volumes"])

    def amounts(words):
        return [sum(v*q[k] for v,q in zip(volumes,map(exact_words,words),strict=True)) for k in range(4)]

    before = amounts(run["initial_words"])
    weights = (Q(1),) if run["method_used"] == "forward-euler" else (Q(1,6),Q(1,6),Q(2,3))
    for step in run["steps"]:
        dt = Q(decode(step["dt_word"]))
        native = step["native"]
        ledger = native["ledger"]
        stages = [stage for stage in native["stages"] if "boundary" in stage]
        integrated = [[Q(0) for _ in range(4)] for _ in patch_slots]
        scale = [Q(0)]*4
        for stage, weight in zip(stages, weights, strict=True):
            exact_patches = [[Q(0) for _ in range(4)] for _ in patch_slots]
            native_patches = [[0.0]*4 for _ in patch_slots]
            for face, patch_index in zip(stage["boundary"], incidence_patches, strict=True):
                for k, transfer in enumerate(map(decode,face["transfer_words"])):
                    exact_patches[patch_index][k] += Q(transfer)
                    native_patches[patch_index][k] += transfer
            assert stage["patch_transfer_words"] == [list(map(word,x)) for x in native_patches], "native-patch-words"
            for total, patch in zip(integrated,exact_patches,strict=True):
                for k, value in enumerate(patch):
                    total[k] += dt*weight*value
                    scale[k] += dt*weight*abs(value)
        actual = ledger["integrated_transfers_by_patch"]
        assert integrated == [list(map(Q, record)) for record in actual], "native-patch-integral"
        assert before == list(map(Q,ledger["amount_before"])), "native-amount-before"
        after = list(map(Q,ledger["amount_after"]))
        if "output_words" in native["stages"][-1]:
            assert after == amounts(native["stages"][-1]["output_words"]), "native-amount-after"
        residual = [y-x+sum(p[k] for p in integrated) for k,(x,y) in enumerate(zip(before,after,strict=True))]
        normalized = [abs(r)/(1+abs(x)+abs(y)+v) for r,x,y,v in zip(residual,before,after,scale,strict=True)]
        assert residual == list(map(Q,ledger["signed_component_defect"])), "native-signed-defect"
        assert normalized == list(map(Q,ledger["normalized_component_defect"])), "native-normalized-defect"
        assert all(x <= Q(1,68719476736) for x in normalized), "native-component-budget"
        before = after
        for total, row in zip(accumulated, integrated, strict=True):
            for k, value in enumerate(row):
                total[k] += value
        if step["reference"] is not None:
            check_entropy_ledger(step["reference"],dt,weights)
    assert before == amounts(run["final_words"]), "native-final-amount"
    return {name:list(map(str,accumulated[index])) for name,index in patch_slots.items()}


def vortex_primitive(g, strength, x, y, t):
    offset = x - 7/4 - t
    radius2 = offset**2 + y**2
    temp = 1 - (g-1)*strength**2/(8*g*math.pi**2)*math.exp(1-radius2)
    rho = temp**(1/(g-1))
    swirl = strength/(2*math.pi)*math.exp((1-radius2)/2)
    return (rho, rho**g, 1-y*swirl, offset*swirl)


def check_vortex(row, run):
    variant = FIXTURES["vortex"]
    g = number(variant["gamma"])
    strength = number(variant["strength"])
    t = float(Q(run["time_exact"]))
    assert t == 0.5
    west = []
    density = []
    volumes = list(map(decode,run["mesh"]["volumes"]))
    for v,(x,y),initial,words in zip(volumes,run["mesh"]["centres"],run["initial_words"],run["final_words"],strict=True):
        x,y = decode(x),decode(y)
        rho, p, vx, vy = vortex_primitive(g,strength,x,y,0)
        expected = conserved(rho,(vx,vy),p,g)
        assert all(abs(decode(bits)-value) <= 2**-44*(1+abs(value))
                   for bits,value in zip(initial,expected,strict=True))
        rho_ref, p_ref, _, _ = vortex_primitive(g, strength, x, y, t)
        u = tuple(map(decode,words))
        density.append(v*abs(u[0]-rho_ref))
        if x < 7/4:
            west.append((v,abs(pressure(g,u)-p_ref)))
    crossing = []
    sample_count = 0
    exact_data = row["id"].endswith("-exact")
    for step in run["steps"]:
        for stage in step["native"]["stages"]:
            if "boundary" not in stage:
                continue
            stage_time = decode(stage["time_word"])
            east = []
            for slot, (face, geometry) in enumerate(zip(stage["boundary"],run["mesh"]["outside"],strict=True)):
                x, y = map(decode,geometry["sample_words"])
                expected = vortex_primitive(g,strength,x,y,stage_time) if exact_data else (1,1,1,0)
                assert face["branch"] == "far-field"
                assert [sample["field"] for sample in face["samples"]] == ["rho","p","vx","vy"]
                for sample, value in zip(face["samples"],expected,strict=True):
                    assert abs(decode(sample["word"])-value) <= 2**-44*(1+abs(value))
                    sample_count += 1
                if geometry["patch"] == "east" and stage_time == 0.25:
                    assert x == 2
                    east.append({"incidence":slot,"samples":face["samples"]})
            if east:
                crossing.append({"step":step["step"],"label":stage["label"],"samples":east,
                                 "patch_transfer_words":stage["patch_transfer_words"][run["patches"].index("east")]})
    east_count = int(row["id"].split("-")[1])
    assert len(crossing) == 2 and all(len(item["samples"]) == east_count for item in crossing)
    assert run["evidence"] == "empirical" and all(step["reference"] is None for step in run["steps"])
    return {"analytic_crossing":"1/4","east_crossing_stages":crossing,"primitive_samples_checked":sample_count,
            "density_l1":sum(density)/sum(volumes), "upstream_pressure_l1":sum(v*p for v,p in west)/sum(v for v,_ in west),
            "reflected_amplitude":max(p for _,p in west), "integrated_transfers_by_patch":native_patch_integrals(run)}


def check_run(row, report):
    run = report["run"]
    assert report["status"] == "complete" and run["prefix"] == row["configuration"]["steps"]
    assert Q(run["time_exact"]) == Q(row["expected"]["time"])
    assert hashlib.sha256(json_bytes(run)).hexdigest() == report["trace_sha256"]
    assert run["reconstruction_used"] == "first-order" and run["boundary_policy"] == "euler-physical-v1"
    check_schedule(case(row),run)
    if row["kind"] == "empirical":
        return check_vortex(row,run)
    assert run["evidence"] == "per-step-real"
    stage_cfls = []
    for step in run["steps"]:
        native, ref = step["native"], step["reference"]
        stages = [stage for stage in native["stages"] if "boundary" in stage]
        assert [x["label"] for x in stages] == ([0] if row["configuration"]["integrator"] == "fe" else [0,1,3])
        assert all(abs(Q(x)) <= Q(1,68719476736) for x in native["ledger"]["normalized_component_defect"])
        for x in stages:
            stage_cfls.append(decode(step["dt_word"])*max(map(decode,x["local_rate_words"])))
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
    check_exact_reference(row,run)
    return {"minimum_stage_cfl":min(stage_cfls),"maximum_stage_cfl":max(stage_cfls),"time_exact":run["time_exact"],
            "integrated_transfers_by_patch":native_patch_integrals(run)}


def check_independent_mutations(row, original):
    def time_word(run):
        run["steps"][0]["native"]["stages"][1]["time_word"] = word(0)

    def amount_after(run):
        run["steps"][0]["reference"]["stages"][0]["amount_after"] = ["0"]*4

    def patch_integral(run):
        run["steps"][0]["native"]["ledger"]["integrated_transfers_by_patch"][1] = ["123"]*4

    def translated_clock(run):
        for step in run["steps"]:
            step["start_time_exact"] = str(Q(step["start_time_exact"])+1)
            step["start_time_word"] = word(decode(step["start_time_word"])+1)
            for stage in step["native"]["stages"]:
                if "time_word" in stage:
                    stage["time_word"] = word(decode(stage["time_word"])+1)
            for stage in step["reference"]["stages"]:
                if "time" in stage:
                    stage["time"] = str(Q(stage["time"])+1)

    def rate(run):
        run["steps"][0]["native"]["stages"][0]["local_rate_words"][0] = word(10**6)

    def native_amount(run):
        run["steps"][0]["native"]["ledger"]["amount_after"] = ["0"]*4

    def signed_defect(run):
        run["steps"][0]["native"]["ledger"]["signed_component_defect"] = ["123"]*4

    def entropy_upper(run):
        ref = run["steps"][0]["reference"]
        ref["certified_entropy_balance_upper"] = str(Q(ref["certified_entropy_balance_upper"])+1)

    def wrong_fe_kind(run):
        run["steps"][0]["native"]["stages"][0]["kind"] = "blend"

    def inverted_stage_entropy(run):
        run["steps"][0]["reference"]["stages"][1]["entropy_before"] = {"lower":"123","upper":"-123"}

    def inverted_step_entropy(run):
        ref = run["steps"][0]["reference"]
        for bounds in (ref["entropy_at_final"],ref["observed_entropy_balance"]):
            bounds["lower"], bounds["upper"] = "-123", "-124"

    def shifted_entropy(run):
        ref = run["steps"][0]["reference"]
        for bounds in (ref["stages"][0]["entropy_before"],ref["entropy_at_final"]):
            for end in ("lower","upper"):
                bounds[end] = str(Q(bounds[end])+100)

    def overlapping_entropy(run):
        gamma, = exact_words([run["gamma_word"]])
        volumes = exact_words(run["mesh"]["volumes"])
        states = [exact_words(bits) for bits in run["initial_words"]]
        point = audit_eta(gamma,volumes,states)[0]
        ref = run["steps"][0]["reference"]
        bounds = ref["stages"][0]["entropy_before"]
        for end, other in (("lower","upper"),("upper","lower")):
            balance = ref["observed_entropy_balance"]
            balance[end] = str(Q(balance[end])+Q(bounds[other])-point)
        bounds["lower"] = bounds["upper"] = str(point)

    def crossing_patch(run):
        stage = next(x for step in run["steps"] for x in step["native"]["stages"] if x.get("time_word") == word(1/4))
        stage["patch_transfer_words"][run["patches"].index("east")] = [word(123)]*4

    mutations = {
        "tube-1d-far-field": [(translated_clock,"schedule-start")],
        "channel-2d-ssprk3": [(time_word,"native-stage-time"), (amount_after,"exact-amount-after"),
            (patch_integral,"native-patch-integral"), (rate,"native-cell-rates"),
            (native_amount,"native-amount-after"), (signed_defect,"native-signed-defect"),
            (entropy_upper,"entropy-certified-upper"), (wrong_fe_kind,"native-fe-kind"),
            (inverted_stage_entropy,"entropy-interval-order:stage-before"),
            (inverted_step_entropy,"entropy-interval-order:step-final"),
            (shifted_entropy,"entropy-interval-state:stage-before"),
            (overlapping_entropy,"entropy-interval-state:stage-before")],
        "vortex-16-exact": [(crossing_patch,"native-patch-words")],
    }
    rejected = []
    for mutate, reason in mutations[row["id"]]:
        report = deepcopy(original)
        mutate(report["run"])
        report["trace_sha256"] = hashlib.sha256(json_bytes(report["run"])).hexdigest()
        try:
            check_run(row,report)
        except AssertionError as error:
            assert str(error) == reason, (mutate.__name__, error)
            rejected.append(mutate.__name__)
        else:
            raise AssertionError(f"independent oracle accepted {mutate.__name__}")
    return rejected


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
    mesh = run["mesh"]
    stage = run["steps"][0]["native"]["stages"][0]
    dt = Q(1,128)
    gamma = Q(3,2)
    specification = {p["name"]:p for p in case(row)["boundary_condition"]["patches"]}
    check_native_external(gamma,mesh,stage,specification)
    expected = native_forward_words(mesh,stage,float(dt))
    assert stage["output_words"] == expected
    for incidence in row["mutation"]["incidences"]:
        face = stage["boundary"][incidence]
        face["transfer_words"][3] = word(decode(face["transfer_words"][3])+1/1024)
    wrong = native_forward_words(mesh,stage,float(dt))
    stage["output_words"] = wrong
    old = [exact_words(bits) for bits in stage["input_words"]]
    new = [exact_words(bits) for bits in wrong]
    volumes = exact_words(mesh["volumes"])
    boundary = [exact_words(f["transfer_words"]) for f in stage["boundary"]]
    before = [sum(v*q[k] for v,q in zip(volumes,old,strict=True)) for k in range(4)]
    after = [sum(v*q[k] for v,q in zip(volumes,new,strict=True)) for k in range(4)]
    transfers = [sum(f[k] for f in boundary) for k in range(4)]
    assert all(b-a+dt*f == 0 for a,b,f in zip(before,after,transfers,strict=True))
    assert wrong != expected
    try:
        check_native_external(gamma,mesh,stage,specification)
    except AssertionError as error:
        assert str(error) == "native-boundary-transfer"
    else:
        raise AssertionError("independent oracle accepted the contaminated FE update")
    return {"status":"refused","reason":"independent-boundary-energy-mismatch",
            "computed_amount_before":list(map(str,before)), "mutated_amount_after":list(map(str,after)),
            "mutated_boundary_transfer":list(map(str,transfers)),
            "mutated_full_state_sha256":hashlib.sha256(json_bytes(wrong)).hexdigest()}


def check_boundary_refusals(work, run):
    data = case(ROWS["tube-1d-far-field"])
    data["model"]["gamma"] = 1.5
    data["mesh"].update(left=-1,right=1,cells=2)
    data["initial_condition"]["fields"] = fields(1,1,[0])
    data["time"].update(integrator="fe",steps=1)
    for p in data["boundary_condition"]["patches"]:
        p["fields"] = fields(1,"1/1152921504606846976",[1])
    target = work/"near-vacuum.json"
    put_json(target,data)
    argv = ["bin/fv1d","--case",str(target),"--output","near-vacuum"]
    refusal = json.loads(run(argv,"native-exterior-far-field",2))
    assert refusal["reason"] == "inadmissible-native-boundary-exterior" and refusal["covered_prefix"] == 0
    face = face_case(ROWS["face-2d-open-sub-in-open"])
    face["gamma_word"] = word(1.5)
    face["area_words"] = [word(-1),word(0)]
    face["fields"] = {name:word(value) for name,value in zip(("rho","p","vx","vy"),(1,2**-60,4,1),strict=True)}
    for regime,owner_vx in (("sub-in",1/4),("sup-in",4)):
        face["owner_words"] = [word(x) for x in conserved(1.,(owner_vx,0),1.,1.5)]
        put_json(target,face)
        refusal = json.loads(run(["bin/fv2d","--f8-face-check",str(target)],"native-exterior-"+regime,2))
        assert refusal["reason"] == "inadmissible-native-boundary-exterior"
        assert refusal["sample_attempts"] == ["rho","p","vx","vy"]

    data["time"]["steps"] = 2
    west,east = data["boundary_condition"]["patches"]
    west["fields"] = fields("if t < 1/256 then 1 else 1/0",1,[0])
    east["fields"] = fields(1,1,[0])
    put_json(target,data)
    generate = ["bin/fv1d","--case",str(target),"--output","later-refusal"]
    verify = ["bin/fv1d","--case",str(target),"--f8-verify","later-refusal"]
    refusal = json.loads(run(generate,"later-refusal",2))
    assert refusal["step"] == 1 and refusal["fe_label"] == 0 and refusal["covered_prefix"] == 1
    path = work/"later-refusal/f8-trace.json"
    saved = json.loads(path.read_bytes())
    assert saved["status"] == "partial" and saved["run"]["prefix"] == 1
    verification = json.loads(run(verify,"verify-covered-prefix",2))
    assert verification["prefix_verified"] and verification["trace_sha256"] == saved["trace_sha256"]
    with path.open("wb") as stream:
        stream.truncate(MATRIX["limits"]["maximum_report_bytes"]+2)
    oversized = json.loads(run(verify,"oversized-trace",4))
    assert oversized["reason"] == "report-limit"
    return {"covered_prefix":1,"verified_prefix_sha256":saved["trace_sha256"]}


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
                if row["id"] == "tube-1d-far-field":
                    data["supplemental_boundary_refusals"] = check_boundary_refusals(work,run)
                if row["id"] in {"tube-1d-far-field","channel-2d-ssprk3","vortex-16-exact"}:
                    data["independent_mutations_rejected"] = check_independent_mutations(row,original)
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
