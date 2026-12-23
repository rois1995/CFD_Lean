"""Independent decoded-word oracle for the reconstruction-budget blend."""

import argparse
from copy import deepcopy
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess

from check_f9_installed import canonical, decoded, digest_path, require_trajectory


CORRECTION = "blend-reconstruction"


def state(words):
    return tuple(Fraction(decoded(word)) for word in words)


def dec(q):
    q = Fraction(q)
    return Decimal(q.numerator) / Decimal(q.denominator)


def gas_pressure(gamma, u):
    rho, mx, my, energy = u
    return (gamma - 1) * (energy - (mx*mx + my*my)/(2*rho))


def entropy(gamma, u):
    density = dec(u[0])
    pressure = dec(gas_pressure(gamma, u))
    return -density * (pressure.ln() - dec(gamma)*density.ln())


def relative_entropy(gamma, mean, node):
    """Temperature, density and kinetic contributions evaluated separately."""
    rho, new_rho = mean[0], node[0]
    old_temp = gas_pressure(gamma, mean)/rho
    new_temp = gas_pressure(gamma, node)/new_rho
    a, b = dec(new_rho/rho), dec(new_temp/old_temp)
    speed_delta = sum((node[k]/new_rho - mean[k]/rho)**2 for k in (1, 2))
    return (dec((gamma-1)*rho)*(a*a.ln()-a+1) + dec(new_rho)*(b-1-b.ln()) +
            dec((gamma-1)*new_rho*speed_delta/(2*old_temp)))


def bound(receipt):
    lo, hi = (Fraction(receipt[k]) for k in ("lower", "upper"))
    assert lo <= hi
    if receipt["witness"] == "exact-identity":
        assert receipt["precision_bits"] is None and lo == hi
    else:
        assert receipt["witness"] == "outward-interval"
        assert receipt["precision_bits"] in (160, 320, 640, 1024)
        assert receipt["identity_id"] is None
    return lo, hi


def encloses(receipt, value):
    lo, hi = map(dec, bound(receipt))
    # This slack covers the independent decimal evaluation outside the product's enclosure.
    slack = Decimal(10)**-370 * max(1, abs(value), abs(lo), abs(hi))
    assert lo-slack <= value <= hi+slack, (receipt, value)


def groups_at(stage, i):
    return [point for axis in ("column", "row") for cell in stage[f"raw_{axis}_samples"][i:i+1]
            for group in cell for key in ("left_words", "middle_words", "right_words")
            if (point := group[key]) is not None]


def cell_check(gamma, stage, receipt):
    means = list(map(state, stage["input_words"]))
    after = list(map(state, stage["output_words"]))
    weights = list(map(Fraction, receipt["sample_weights"]))
    assert all(w > 0 for w in weights) and sum(weights) == 1
    assert len(receipt["cells"]) == len(means)
    for i, (mean, final, row) in enumerate(zip(means, after, receipt["cells"], strict=True)):
        samples = list(map(state, groups_at(stage, i)))
        assert len(samples) == len(weights)
        assert row["cell"] == i and state(row["output_words"]) == final
        assert Fraction(row["density"]) == final[0] > 0
        assert Fraction(row["pressure"]) == gas_pressure(gamma, final) > 0
        reconstructed = [sum(w*q[k] for w, q in zip(weights,samples,strict=True)) for k in range(4)]
        moment = [m-u for m,u in zip(reconstructed,mean,strict=True)]
        assert list(map(Fraction, row["decoded_mean_residual"])) == moment
        for k, residual in enumerate(moment):
            scale = max(1, abs(mean[k]), sum(w*abs(q[k]) for w,q in zip(weights,samples,strict=True)))
            assert abs(residual) <= scale/2**40
        raw = sum(dec(w)*entropy(gamma,q) for w,q in zip(weights,samples,strict=True)) - entropy(gamma, mean)
        allowance = sum(dec(w)*relative_entropy(gamma,mean,q) for w,q in zip(weights,samples,strict=True))
        encloses(row["raw_entropy_gap"], raw)
        encloses(row["mean_correction"], raw - allowance)
        encloses(row["allowance"], allowance)
        if row["allowance"]["identity_id"] == "constant-reconstruction":
            assert all(q == mean for q in samples)
        assert bound(row["budget_residual"])[1] <= 0
    return means, after


def comparator_cell(label, row):
    residual = row["budget_residual"]
    zero = residual["identity_id"]
    precision = residual["precision_bits"]
    allowance = row["allowance"]
    if zero is None:
        allowance = allowance | {"identity_id":None,"precision_bits":precision,"witness":"outward-interval"}
    return {key:row[key] for key in ("cell","density","pressure","unbudgeted_residual","budget_residual")} | {
        "stage_label":label,"allowance":allowance,"reason":None,
        "witness":{"kind":residual["witness"],"precision_bits":precision,"identity_id":zero}}


def check_trial_prefix(visit):
    faces = [row for kind in ("interior", "boundary") for row in visit[kind]]
    positions = {(kind, row["face"]): offset
                 for kind, shift in (("interior",0),("boundary",len(visit["interior"])))
                 for offset, row in enumerate(visit[kind],shift)}
    final = [Fraction(row["factor"]) for row in faces]
    trials = visit["trials"]
    accepted_rows = {row["cell"]:row for row in visit["cells"]}
    if visit["selection_reason"] == "high-unavailable":
        assert not trials and not any(final) and visit["failure"]
        return
    assert trials and trials[0]["scope"] == "all-high" and trials[0]["face"] is None
    share = [Fraction(0)]*len(faces)
    seen = -1
    best = Fraction(0)
    for trial in trials:
        fraction = Fraction(trial["factor"])
        assert 0 < fraction <= 1
        if trial["scope"] == "all-high":
            values = [Fraction(1)]*len(faces)
            assert fraction == 1
        else:
            assert trials[0]["status"] != "passed"
            face = trial["face"]
            index = positions[face["location"], face["index"]]
            assert index in (seen, seen+1)
            if index != seen:
                if seen >= 0:
                    share[seen] = best
                seen, best = index, Fraction(0)
            values = share.copy()
            values[index] = fraction
            if trial["status"] == "passed":
                best = fraction
        expected = [f"{q.numerator}/{q.denominator}" for q in values]
        comparison = trial["comparison"]
        assert comparison["factors_sha256"] == sha256(canonical(expected)).hexdigest()
        if comparison["kind"] == "regime-refused":
            assert comparison["representative"] is None and comparison["cells_sha256"] is None
            assert trial["status"] == "illegal-fractional-regime"
        else:
            row = comparison["representative"]
            assert comparison["location"] == {"cell": row["cell"]}
            assert row["stage_label"] == comparison["label"]
            assert (row["reason"] is None) == (trial["status"] == "passed")
            if trial["scope"] == "all-high":
                cells = sorted(accepted_rows)
            else:
                face = faces[index]
                cells = [face["owner"]["cell"]]
                if trial["face"]["location"] == "interior":
                    cells.append(face["neighbor"]["cell"])
                cells.sort()
            assert row["cell"] in cells
            if len(cells)==1 or (row["reason"] is not None and row["cell"]==cells[0]):
                assert comparison["cells_sha256"] == sha256(canonical([row])).hexdigest()
            elif row["reason"] is None and final == values:
                rows = [comparator_cell(comparison["label"],accepted_rows[i]) for i in cells]
                assert row in rows
                assert comparison["cells_sha256"] == sha256(canonical(rows)).hexdigest()
    if trials[0]["status"] == "passed":
        assert len(trials) == 1 and final == [Fraction(1)]*len(faces)
    else:
        share[seen] = best
        assert share == final


def check_combination(gamma, initial, previous, visit, coefficients):
    report = visit["combination_entropy_check"]
    a, b = map(Fraction, report["coefficients"])
    assert (a, b) == coefficients
    assert report["label"] == visit["label"]
    assert report["output_words"] == visit["output_words"]
    assert report["input_word_digests"] == [sha256(canonical(x)).hexdigest() for x in (initial,previous)]
    left, right, out = (list(map(state,x)) for x in (initial,previous,visit["output_words"]))
    for i, (l, r, value, row) in enumerate(zip(left,right,out,report["cells"],strict=True)):
        assert row["cell"] == i
        assert tuple(map(Fraction,row["component_residual"])) == tuple(
            actual - a*x - b*y for actual,x,y in zip(value,l,r,strict=True))
        weighted = dec(a)*entropy(gamma,l)+dec(b)*entropy(gamma,r)
        encloses(row["weighted_input_entropy"],weighted)
        encloses(row["output_entropy"],entropy(gamma,value))
        encloses(row["entropy_defect"],entropy(gamma,value)-weighted)
        if row["entropy_defect"]["identity_id"] == "identical-combination":
            assert l == r == value


def direct_charge(gamma, area, mean, transfer):
    rho, mx, my, _ = map(dec, mean)
    p = dec(gas_pressure(gamma, mean))
    gas = dec(gamma)
    internal = (mx*mx+my*my)/(2*rho)
    slope = (gas-1)/p
    variables = (gas - p.ln() + gas*rho.ln() - slope*internal,
                 slope*mx, slope*my, -slope*rho)
    return sum(v*dec(f) for v,f in zip(variables,transfer,strict=True)) - (gas-1)*(mx*dec(area[0])+my*dec(area[1]))


def paired_entropy(eta, area, rate, left, right):
    def velocity(row):
        return sum(a*m for a,m in zip(area,row[1:3],strict=True))/row[0]
    l, r = eta(left), eta(right)
    return (dec(velocity(left))*l+dec(velocity(right))*r-dec(rate)*(r-l))/2


def weak_pair_multiplier(mean, left, right, area, weight):
    if left != mean or right != mean:
        return None
    return weight*sum(a*m for a,m in zip(area,mean[1:3],strict=True))/mean[0]


def check_weak_mean_bounds(receipt, value, unchanged, multiplier):
    assert bound(receipt)[1] <= 0
    exact = unchanged and multiplier == 0
    if exact:
        assert receipt["identity_id"] == "same-entropy-record"
        assert receipt["witness"] == "exact-identity" and bound(receipt) == (0,0)
    else:
        assert receipt["witness"] == "outward-interval"
    encloses(receipt,value)


def check_weak_identity_discriminator():
    gamma = Fraction(3,2)
    mean = tuple(map(Fraction,(1,0,0,2)))
    different = (Fraction(1),Fraction(1,4),Fraction(0),Fraction(65,32))
    area = (Fraction(1),Fraction(0))
    weight = Fraction(1)
    assert gas_pressure(gamma,mean) == gas_pressure(gamma,different) == 1
    assert entropy(gamma,mean) == entropy(gamma,different) == 0
    enclosure = {"lower":"0/1","upper":"0/1","witness":"outward-interval",
                 "identity_id":None,"precision_bits":160}
    forged = enclosure | {"witness":"exact-identity","identity_id":"same-entropy-record",
                          "precision_bits":None}
    assert weak_pair_multiplier(mean,mean,mean,area,weight) == 0
    check_weak_mean_bounds(forged,Decimal(0),True,Fraction(0))
    for left,right in ((mean,different),(different,mean)):
        coefficient = weak_pair_multiplier(mean,left,right,area,weight)
        assert coefficient is None
        check_weak_mean_bounds(enclosure,Decimal(0),True,coefficient)
        try:
            check_weak_mean_bounds(forged,Decimal(0),True,coefficient)
        except AssertionError:
            pass
        else:
            raise AssertionError("an unequal state was accepted as an exact weak witness")


def check_low_seed(gamma, means, stage, visit, run):
    from check_f8_installed import conserved, physical, word

    @cache
    def eta(value):
        return entropy(gamma,value)

    receipt = visit["low_seed_check"]
    assert receipt["status"] == "verified" and receipt["dt_word"] == visit["dt_word"]
    assert receipt["input_sha256"] == sha256(canonical(stage["input_words"])).hexdigest()
    component = [[0.0]*4 for _ in means]
    outgoing = [Decimal(0) for _ in means]
    symbolic = [Fraction(0) for _ in means]
    weak_symbolic = symbolic.copy()
    dimension = run["dimension"]
    weno = run["reconstruction"] == "weno-js5"
    normal = [Fraction(1,6),Fraction(2,3),Fraction(1,6)] if weno else [Fraction(1,2)]*2
    transverse = [Fraction(5,18),Fraction(4,9),Fraction(5,18)] if dimension == 2 and weno else [Fraction(1)]
    weights = [t*n/dimension for t in transverse for n in normal]*dimension
    assert list(map(Fraction,visit["sample_weights"])) == weights and sum(weights) == 1
    for group in ("interior", "boundary"):
        for face in visit[group]:
            low = face["low"]
            owner = face["owner"]["cell"]
            left = means[owner]
            nodes = low["node_records"]
            area = tuple(map(Fraction,map(decoded,face["area_words"])))
            incidence = [(owner,1)]
            if group == "interior":
                neighbor = face["neighbor"]["cell"]
                incidence.append((neighbor,-1))
            branches = [node["regime"] for node in nodes]
            direct = [node["speed_ref"]["source"] == "direct" for node in nodes]
            flux = state(low["transfer_words"])
            identity = weak_multiplier = None
            if all(direct):
                numerical = direct_charge(gamma,area,left,flux)
                if left[0] == gas_pressure(gamma,left) == 1 and flux == physical(gamma,area,left):
                    identity = weak_multiplier = Fraction(0)
            else:
                # The patch policy fixes direct versus state-based at every site of one face.
                assert not any(direct)
                numerical, weak_multiplier = Decimal(0), Fraction(0)
                zero = True
                for weight,node,branch in zip(face["face_weight_words"],nodes,branches,strict=True):
                    if branch == "interior":
                        right = means[neighbor]
                    elif branch == "copy-owner":
                        right = left
                    else:
                        assert branch == "far-field"
                        fields = {v["field"]:decoded(v["word"]) for v in node["fields"]}
                        right = state([word(v) for v in conserved(fields["rho"],(fields["vx"],fields["vy"]),
                                                                  fields["p"],float(gamma))])
                    w = Fraction(decoded(weight))
                    numerical += dec(w) * paired_entropy(eta,area,Fraction(decoded(node["rate_word"])),left,right)
                    zero &= all(u[0] == gas_pressure(gamma,u) == 1 for u in (left,right))
                    part = weak_pair_multiplier(left,left,right,area,w)
                    weak_multiplier = None if part is None or weak_multiplier is None else weak_multiplier+part
                if zero:
                    identity = Fraction(0)
                else:
                    identity = weak_multiplier
            for cell,sign in incidence:
                outgoing[cell] += sign*numerical
                if identity is None or symbolic[cell] is None:
                    symbolic[cell] = None
                else:
                    symbolic[cell] += sign*identity
                if weak_multiplier is None or weak_symbolic[cell] is None:
                    weak_symbolic[cell] = None
                else:
                    weak_symbolic[cell] += sign*weak_multiplier
                for k, transfer in enumerate(flux):
                    component[cell][k] += sign*float(transfer)
    dt = decoded(visit["dt_word"])
    volumes = run["mesh"]["volumes"]
    reference = run["reference_volumes"]
    for i, (mean, flow, q, row) in enumerate(zip(means,component,outgoing,receipt["cells"],strict=True)):
        final = state(row["output_words"])
        assert row["cell"] == i and Fraction(row["density"]) == final[0] > 0
        assert Fraction(row["pressure"]) == gas_pressure(gamma,final) > 0
        rate = dt / decoded(volumes[i])
        assert final == tuple(Fraction(float(u)-rate*f) for u,f in zip(mean,flow,strict=True))
        bounds = row["zero_credit_residual"]
        assert bound(bounds)[1] <= 0
        if bounds["identity_id"] == "same-entropy-record":
            assert final == mean and symbolic[i] == 0
        value = eta(final)-eta(mean)+dec(Fraction(dt)/Fraction(reference[i]))*q
        encloses(bounds,value)
        assert len(groups_at(stage,i)) == len(weights)
        sample_average = dec(sum(weights))*eta(mean)
        weak_value = eta(final)-sample_average+dec(Fraction(dt)/Fraction(reference[i]))*q
        check_weak_mean_bounds(row["weak_mean_residual"],weak_value,final == mean,weak_symbolic[i])


def check_stage_rates(case, step, stage, visit, mesh):
    rates = [0.0]*len(mesh["volumes"])
    for kind in ("interior","boundary"):
        for face,applied in zip(visit[kind],stage[kind],strict=True):
            endpoints = []
            for name in ("low","high"):
                branch = face[name]
                if branch["status"] == "available":
                    rate = max(decoded(node["rate_word"]) for node in branch["node_records"])
                    assert decoded(branch["rate_word"]) == rate, "integrated reconstruction endpoint rate"
                    endpoints.append(rate)
            accepted = max(endpoints)
            assert accepted == decoded(applied["rate_word"]) == decoded(face["accepted_rate_word"]), (
                "applied reconstruction face rate")
            rates[face["owner"]["cell"]] += accepted
            if kind=="interior":
                rates[face["neighbor"]["cell"]] += accepted
    checked = [q/(2*decoded(v)) for q,v in zip(rates,mesh["volumes"],strict=True)]
    assert checked == list(map(decoded,stage["cell_rate_words"])), "assembled reconstruction cell rates"
    assert decoded(step["dt_word"])*max(checked) <= case["time"].get("cfl_max",1), "checked actual stage CFL"


def stage_check(case, step, stage, run):
    mesh = run["mesh"]
    visit = stage["reconstruction_blend"]
    assert visit["schema_version"] == 1 and visit["requested"] == CORRECTION
    assert visit["time_word"] == stage["time_word"] and visit["dt_word"] == step["dt_word"]
    gamma = Fraction(decoded(visit["gamma_word"]))
    assert gamma == Fraction(case["model"]["gamma"])
    means, after = cell_check(gamma, stage, visit)
    check_trial_prefix(visit)
    check_stage_rates(case,step,stage,visit,mesh)
    check_low_seed(gamma,means,stage,visit,run)
    outgoing = [(Fraction(0), Fraction(0)) for _ in means]
    patch_bounds, direct_bounds = {}, {}
    seen = set()
    for group in ("interior", "boundary"):
        for face, applied in zip(visit[group], stage[group], strict=True):
            assert face["face"] == applied["face"]
            assert face["applied_transfer_words"] == applied["transfer_words"]
            assert face["accepted_rate_word"] == applied["rate_word"]
            low, high, factor = face["low"], face["high"], Fraction(face["factor"])
            assert 0 <= factor <= 1
            if factor == 0:
                assert low["transfer_words"] == applied["transfer_words"]
            elif factor == 1:
                assert high["transfer_words"] == applied["transfer_words"]
            else:
                f = float(factor)
                expected = [l + f * (h - l) for l, h in zip(map(decoded, low["transfer_words"]),
                            map(decoded, high["transfer_words"]), strict=True)]
                assert list(map(decoded, applied["transfer_words"])) == expected
                assert [n["regime"] for n in low["node_records"]] == [n["regime"] for n in high["node_records"]]
            for side, endpoint in (("low", low), ("high", high)):
                for j, node in enumerate(endpoint["node_records"] or []):
                    speed = node["speed_ref"]
                    if speed["source"] == "selected":
                        key = (side, group, face["face"], j)
                        assert speed["selection_ref"] == dict(zip(("endpoint","location","face","node"),key,strict=True))
                        seen.add(key)
                    else:
                        assert speed["selection_ref"] is None
            lo, hi = bound(face["paired_entropy"])
            owners = [(face["owner"]["cell"], 1)]
            if group == "interior":
                neighbor = face["neighbor"]["cell"]
                assert neighbor == applied["neighbor"]
                owners.append((neighbor, -1))
            else:
                patch = face["patch"]
                assert patch == applied["patch"]
                before = patch_bounds.get(patch, (0, 0))
                patch_bounds[patch] = before[0]+lo, before[1]+hi
                direct = face["direct_charge"]
                old_direct = direct_bounds.get(patch,(0,0))
                direct_bounds[patch] = old_direct
                if direct is not None:
                    d0,d1 = bound(direct)
                    direct_bounds[patch] = (old_direct[0]+d0,old_direct[1]+d1)
                    u = means[face["owner"]["cell"]]
                    area = tuple(Fraction(decoded(w)) for w in face["area_words"])
                    flux = state(face["applied_transfer_words"])
                    encloses(direct, direct_charge(gamma,area,u,flux))
            for i, sign in owners:
                a, b = outgoing[i]
                outgoing[i] = (a+lo, b+hi) if sign > 0 else (a-hi, b-lo)
    evidence = visit["endpoint_speed_evidence"]
    verified = {(v["endpoint"], v["location"], v["face"], v["node"]) for v in evidence}
    assert len(evidence) == len(verified) and verified == seen
    h = Fraction(decoded(step["dt_word"]))
    for i, ((lo, hi), row) in enumerate(zip(outgoing, visit["cells"], strict=True)):
        mass = Fraction(run["reference_volumes"][i])
        increment = entropy(gamma, after[i]) - entropy(gamma, means[i])
        interval = (increment+dec(h*lo/mass), increment+dec(h*hi/mass))
        recorded = tuple(map(dec, bound(row["unbudgeted_residual"])))
        assert max(recorded[0],interval[0]) <= min(recorded[1],interval[1])+Decimal("1e-360")
    patch_names = [p["patch"] for p in visit["patches"]]
    assert len(set(patch_names)) == len(patch_names) and set(patch_bounds) <= set(patch_names)
    for patch in visit["patches"]:
        for key,by_name in (("paired_entropy",patch_bounds),("direct_charge",direct_bounds)):
            lo,hi = by_name.get(patch["patch"],(0,0))
            a,b = bound(patch[key])
            assert a <= lo <= hi <= b


def high_transfer_visits(trace):
    for step in trace["run"]["steps"]:
        for stage in step["stages"]:
            if stage["kind"]!="forward":
                continue
            blend = stage["reconstruction_blend"]
            if blend["selection_reason"] not in ("all-high","face-limited"):
                continue
            if any(Fraction(face["factor"])>0 and face["high"]["status"]=="available" and
                   face["applied_transfer_words"]!=face["low"]["transfer_words"]
                   for group in ("interior","boundary") for face in blend[group]):
                yield blend


def has_high_transfer(trace):
    return next(high_transfer_visits(trace),None) is not None


def high_transfer_branches(trace):
    branches = set()
    for visit in high_transfer_visits(trace):
        if not visit["boundary"]:
            branches.add("periodic")
        for face in visit["boundary"]:
            endpoint=face["high"]
            if Fraction(face["factor"])>0 and endpoint["status"]=="available":
                branches.update(row["regime"] for row in endpoint["node_records"])
    return branches


def check_weak_seed_trace(case, run):
    gamma = Fraction(case["model"]["gamma"])
    with localcontext() as context:
        context.prec = 400
        for step in run["steps"]:
            for stage in step["stages"]:
                if stage["kind"] == "forward":
                    visit = stage["reconstruction_blend"]
                    means = list(map(state,stage["input_words"]))
                    check_low_seed(gamma,means,stage,visit,run)


def check_step_total(integrator,step,run):
    forward,combinations = {
        "fe":({0:1},{}),
        "ssprk2":({0:Fraction(1,2),1:Fraction(1,2)},{2:1}),
        "ssprk3":({0:Fraction(1,6),1:Fraction(1,6),3:Fraction(2,3)},{2:Fraction(2,3),4:1}),
    }[integrator]
    zero = (0,0)
    allowance,defect = zero,zero
    paired,direct = {},{}
    volumes = list(map(Fraction,run["reference_volumes"]))
    dt = Fraction(decoded(step["dt_word"]))
    seen_forward,seen_combination = [],[]

    def weighted(total,coefficient,row):
        lo,hi = bound(row)
        return total[0]+coefficient*lo,total[1]+coefficient*hi

    def covers(expected,row):
        a,b = bound(row)
        assert a <= expected[0] <= expected[1] <= b, "completed reconstruction entropy ledger"

    for visit in step["stages"]:
        label = visit["label"]
        if visit["kind"] == "forward":
            weight = forward[label]
            seen_forward.append(label)
            receipt = visit["reconstruction_blend"]
            for v,cell in zip(volumes,receipt["cells"],strict=True):
                allowance = weighted(allowance,weight*v,cell["allowance"])
            for p in receipt["patches"]:
                name = p["patch"]
                paired[name] = weighted(paired.get(name,zero),weight*dt,p["paired_entropy"])
                direct[name] = weighted(direct.get(name,zero),weight*dt,p["direct_charge"])
        else:
            assert visit["kind"] == "blend"
            weight = combinations[label]
            seen_combination.append(label)
            for v,cell in zip(volumes,visit["combination_entropy_check"]["cells"],strict=True):
                defect = weighted(defect,weight*v,cell["entropy_defect"])
    assert seen_forward == list(forward) and seen_combination == list(combinations)
    total = step["reconstruction_blend_total"]
    assert tuple(map(Fraction,total["weights"])) == tuple(forward.values())
    assert total["component_residual"] == step["components"]["signed_component_defect"]
    covers(allowance,total["allowance"])
    covers(defect,total["combination_entropy_defect"])
    covers(tuple(a+b for a,b in zip(allowance,defect,strict=True)),total["entropy_upper_bound"])
    for field,computed in (("paired_patch_entropy",paired),("direct_numerical_charge",direct)):
        rows = total[field]
        assert [p["patch"] for p in rows] == list(computed)
        for row in rows:
            covers(computed[row["patch"]],row["interval"])


def check_trace(case, trace):
    run = require_trajectory(trace)["run"]
    assert run["correction"] == CORRECTION
    assert sha256(canonical(run)).hexdigest() == trace["trace_sha256"]
    with localcontext() as context:
        context.prec = 400
        initial = run["initial_words"]
        gamma = Fraction(case["model"]["gamma"])
        integrator = case["time"]["integrator"]
        for step in run["steps"]:
            previous = initial
            for stage in step["stages"]:
                if stage["kind"] == "forward":
                    stage_check(case, step, stage, run)
                else:
                    if integrator == "ssprk2":
                        coefficients = (Fraction(1,2),)*2
                    elif stage["label"] == 2:
                        coefficients = (Fraction(3,4),Fraction(1,4))
                    else:
                        coefficients = (Fraction(1,3),Fraction(2,3))
                    check_combination(gamma,initial,previous,stage,coefficients)
                previous = stage["output_words"]
            check_step_total(integrator,step,run)
            initial = previous
    return len(run["steps"])


def example_cases():
    from f9_smooth_contact import make_case
    for dimension, n in ((1, 16), (2, 8)):
        for scheme in ("muscl", "weno-js5"):
            for profile in ("f9-stage-v1", "f9-stage-compact-v1"):
                case = make_case(dimension, n, scheme, CORRECTION, 1/4096)
                case["evidence"]["kind"] = profile
                if profile == "f9-stage-compact-v1":
                    case["time"]["integrator"] = "ssprk3"
                yield f"f9-reconstruction-blend-{dimension}d-{scheme}-{profile}", case


def refusal_cases():
    from check_f8_installed import conserved, fields, indexed_mesh, patch, word
    from f9_smooth_contact import make_case

    for geometry, trigger, profile in product(
        ("bounded-1d","indexed-rectangular","indexed-sheared"),
        ("missing-high-only-inflow-data","fatal-after-recoverable"),
        ("f9-stage-v1","f9-stage-compact-v1","f9-spatial-v1"),
    ):
        dimension = 1 if geometry == "bounded-1d" else 2
        if dimension == 1 and profile == "f9-spatial-v1":
            continue
        calls = ("visit",) if profile == "f9-spatial-v1" else ("visit","planning")
        for call in calls:
            case = make_case(dimension,8,"muscl",CORRECTION,1/4096)
            case["evidence"]["kind"] = profile
            if geometry == "indexed-sheared":
                case["mesh"] = indexed_mesh((8,8),(("0","1"),("0","1")),shear="1/4")
            if trigger == "missing-high-only-inflow-data":
                velocity = [1/4-8*(i+0.5)/8 for i in range(8)]
                west = fields(None,1,None)
                east = fields(1,1,[-8]+[0]*(dimension-1))
                face = 0
            else:
                velocity = [-1/8,-3/8,-5/8,-7/8,7/8,9/8,5/8,1/8]
                west = fields(1,1,[1/4]+[0]*(dimension-1))
                east = fields(None,1,None)
                face = 1 if dimension==1 else 8
            rows = 1 if dimension==1 else 8
            case["initial_condition"]["words"] = [
                list(map(word,conserved(1,[u]+[0]*(dimension-1),1,1.5)))
                for _ in range(rows) for u in velocity
            ]
            patches = [patch("west","open",west),patch("east","open",east)]
            if dimension==2:
                patches.extend(patch(name,"symmetry") for name in ("south","north"))
            case["boundary_condition"]["patches"] = patches
            if call=="planning":
                case["time"] = {"policy":"fixed","integrator":"fe","cfl":1/256,"cfl_max":1/8,"steps":1}
            name = ".".join(("refusal",trigger,geometry,call,profile))
            yield name, case, face, trigger=="fatal-after-recoverable"


def mixed_gauss_cases():
    from check_f8_installed import conserved, fields, indexed_mesh, patch, word
    from f9_smooth_contact import make_case

    for shape,profile in product(("rectangular","sheared"),
        ("f9-stage-v1","f9-stage-compact-v1","f9-spatial-v1")):
        case = make_case(2,8,"weno-js5",CORRECTION,1/4096)
        case["evidence"]["kind"] = profile
        case["mesh"] = indexed_mesh((8,8),(("0","1"),("0","1")),shear="1/4" if shape=="sheared" else "0")
        # Only the first Gauss node of the lowest west face crosses the
        # zero normal velocity; piecewise-constant owner means are outflow.
        velocity = [(Fraction(1,64)-Fraction(2*j+1,16))/16 for j in range(8)]
        case["initial_condition"]["words"] = [
            list(map(word,conserved(1,[float(u),0],1,1.5))) for u in velocity for _ in range(8)
        ]
        case["boundary_condition"]["patches"] = [
            patch("west","open",fields(2**20,1,[1/4096,0])),patch("east","open",fields(1,1,[-1/16,0])),
            patch("north","symmetry"),patch("south","symmetry"),
        ]
        yield f"refusal.mixed-node-gauss.indexed-{shape}.visit.{profile}",case


def weak_boundary_cases(cases):
    prototype = (cases/"f9-epo-outlet-equality.json").read_bytes()
    for method, changed, compact in product(("muscl","weno-js5"),(False,True),(False,True)):
        config = json.loads(prototype)
        config["initial_condition"]["fields"] = {"rho":"5/4","p":"1","vx":"1/4"}
        for patch in config["boundary_condition"]["patches"]:
            patch.update(kind="far-field",fields={"rho":"5/4","p":"1","vx":"1/4"})
        if changed:
            config["boundary_condition"]["patches"][0]["fields"]["rho"] = "9/8"
        config["scheme"] = {"correction":CORRECTION,"reconstruction":method}
        if method == "muscl":
            config["scheme"]["limiter"] = "vanleer"
        if compact:
            config["evidence"]["kind"] = "f9-stage-compact-v1"
        name = f"f9-weak-boundary-{method}-{'different' if changed else 'matching'}"
        yield (name+"-compact" if compact else name), config, changed, compact


def stage_cases(cases):
    for name, case in example_cases():
        (cases/f"{name}.json").write_bytes(canonical(case))
    for name, case, _, earlier in refusal_cases():
        (cases/f"{name}.json").write_bytes(canonical(case))
        if earlier:
            case["scheme"]["correction"] = "check"
            (cases/f"{name}.earlier.json").write_bytes(canonical(case))
    for name, case in mixed_gauss_cases():
        (cases/f"{name}.json").write_bytes(canonical(case))
    case = json.loads((cases/"f9-epo-outlet-equality.json").read_bytes())
    case["scheme"]["correction"] = CORRECTION
    for name,pressure in (("equality",1),("over-budget",9/8)):
        case["boundary_condition"]["patches"][1]["fields"]["p"] = pressure
        (cases/f"f9-reconstruction-blend-outlet-{name}.json").write_bytes(canonical(case))
    for name, config, _, _ in weak_boundary_cases(cases):
        (cases/f"{name}.json").write_bytes(canonical(config))


def require_mutation_refusal(binary, target, case, run, trace):
    from check_f9_installed import invoke
    native = run/"f9-trace.json"
    original = native.read_bytes()
    trace["trace_sha256"] = sha256(canonical(trace["run"])).hexdigest()
    try:
        native.write_bytes(canonical(trace))
        refused = invoke(binary, target, case, "--f9-verify", run, status=2)
        assert refused["reason"] == "f9-stage-ledger-mismatch"
        return refused
    finally:
        native.write_bytes(original)


def probe_mutations(trace):
    def forward(report):
        return report["run"]["steps"][0]["stages"][0]["reconstruction_blend"]

    for field in ("mean_correction","allowance"):
        changed = deepcopy(trace)
        del forward(changed)["cells"][0][field]
        yield changed
    for field in ("factors_sha256","cells_sha256"):
        changed = deepcopy(trace)
        forward(changed)["trials"][0]["comparison"][field] = "0"*64
        yield changed
    changed = deepcopy(trace)
    del forward(changed)["low_seed_check"]
    yield changed
    changed = deepcopy(trace)
    output = forward(changed)["low_seed_check"]["cells"][0]["output_words"]
    output[0] = str(int(output[0]) ^ 1)
    yield changed
    changed = deepcopy(trace)
    forward(changed)["plan_ref"] = 0
    yield changed
    for field in ("paired_entropy","factor"):
        changed = deepcopy(trace)
        face = forward(changed)["interior"][0]
        if field == "paired_entropy":
            face[field]["upper"] = "1/1"
        else:
            face[field] = "1/2" if face[field] == "1/1" else "1/1"
        yield changed
    changed = deepcopy(trace)
    forward(changed)["boundary"][0]["high"]["node_records"][0]["regime"] = "slip-wall-pressure"
    yield changed
    changed = deepcopy(trace)
    visit = forward(changed)
    visit["patches"].append(deepcopy(visit["patches"][0]))
    yield changed
    changed = deepcopy(trace)
    weights = forward(changed)["sample_weights"]
    weights[0] = "1/1"
    yield changed
    changed = deepcopy(trace)
    stage = changed["run"]["steps"][0]["stages"][0]
    middle = stage["raw_column_samples"][0][0]["middle_words"]
    if middle is not None:
        middle[0] = str(int(middle[0]) ^ 1)
        yield changed


def ledger_mutations(trace):
    for control in ("accepted-face-rate","cell-rate","completed-entropy","trial-cell-digest"):
        bad = deepcopy(trace)
        step = bad["run"]["steps"][0]
        stage = step["stages"][0]
        visit = stage["reconstruction_blend"]
        if control == "accepted-face-rate":
            stage["interior"][0]["rate_word"] = visit["interior"][0]["accepted_rate_word"] = "0"
        elif control == "cell-rate":
            stage["cell_rate_words"][0] = "0"
        elif control == "completed-entropy":
            step["reconstruction_blend_total"]["entropy_upper_bound"].update(lower="-1/1", upper="-1/1")
        else:
            visit["trials"][0]["comparison"]["cells_sha256"] = "0"*64
        bad["trace_sha256"] = sha256(canonical(bad["run"])).hexdigest()
        yield control,bad



def check_weak_boundary(install, target):
    from check_f9_affine_open import full_receipt
    from check_f9_compact import projected_steps
    from check_f9_installed import invoke

    check_weak_identity_discriminator()
    target.mkdir(parents=True,exist_ok=True)
    cases = install/"share/cfdlean/f9"
    binary = install/"bin/fv1d"
    records = {}
    for name, config, changed, compact in weak_boundary_cases(cases):
        case = cases/f"{name}.json"
        assert case.read_bytes() == canonical(config)
        run = target/name
        assert invoke(binary,target,case,"--output",run)["status"] == "complete"
        assert invoke(binary,target,case,"--f9-verify",run)["status"] == "verified"
        native,full = full_receipt(binary,target,case,run)
        check_trace(config,full)
        native_run = native["run"]
        assert native_run["case_sha256"] == digest_path(case)
        assert native_run["executable_sha256"] == digest_path(binary)
        def low_cell(trace):
            stage = trace["run"]["steps"][0]["stages"][0]
            visit = stage["reconstruction_blend"]
            return visit["low_seed_check"]["cells"][0]

        observed = low_cell(full)["weak_mean_residual"]
        assert observed["identity_id"] == (None if changed else "same-entropy-record")
        if changed:
            for control in ("omitted","altered","forged"):
                bad = deepcopy(full)
                row = low_cell(bad)
                if control == "omitted":
                    del row["weak_mean_residual"]
                elif control == "altered":
                    row["weak_mean_residual"]["upper"] = "1/1"
                else:
                    row["weak_mean_residual"] = {"lower":"0/1","upper":"0/1","identity_id":"same-entropy-record",
                                                 "precision_bits":None,"witness":"exact-identity"}
                try:
                    check_weak_seed_trace(config,bad["run"])
                except (AssertionError, KeyError):
                    pass
                else:
                    raise AssertionError(f"weak oracle accepted {control} evidence")
                if compact:
                    bad = deepcopy(native) | {"run": native_run | {"steps":projected_steps(bad["run"])}}
                require_mutation_refusal(binary,target,case,run,bad)
        ledger_checks = []
        if changed and config["scheme"]["reconstruction"] == "muscl":
            for control,bad in ledger_mutations(full):
                try:
                    check_trace(config,bad)
                except AssertionError:
                    pass
                else:
                    raise AssertionError(f"independent reconstruction oracle accepted {control}")
                if compact:
                    bad = deepcopy(native) | {"run": native_run | {"steps":projected_steps(bad["run"])}}
                require_mutation_refusal(binary,target,case,run,bad)
                ledger_checks.append(control)
        records[name] = {"case_sha256":digest_path(case),"executable_sha256":digest_path(binary),
                         "trace_sha256":native["trace_sha256"],"weak_mean_residual":observed,
                         "report_bytes":(run/"f9-trace.json").stat().st_size,"mutations":changed,
                         "ledger_mutations":ledger_checks}
    (target/"weak-boundary.json").write_bytes(canonical(records))


def check_installed(install, target):
    from check_f9_affine_open import full_receipt
    from check_f9_installed import invoke

    target.mkdir(parents=True, exist_ok=True)
    check_weak_boundary(install,target/"weak-boundary")
    for name, config in example_cases():
        case = install/"share/cfdlean/f9"/f"{name}.json"
        binary = install/"bin"/f"fv{config['schema_version']}d"
        run = target/name
        assert invoke(binary, target, case, "--output", run)["status"] == "complete"
        assert invoke(binary, target, case, "--f9-verify", run)["status"] == "verified"
        native = run/"f9-trace.json"
        original = native.read_bytes()
        trace = json.loads(original)
        if config["evidence"]["kind"] == "f9-stage-v1":
            check_trace(config, trace)
            for changed in probe_mutations(trace):
                require_mutation_refusal(binary,target,case,run,changed)
        else:
            _,expanded = full_receipt(binary,target,case,run)
            assert check_trace(config,expanded) == len(trace["run"]["steps"])
            changed = deepcopy(trace)
            stage = changed["run"]["steps"][0]["stages"][0]
            stage["regenerated_stage_sha256"] = "0"*64
            require_mutation_refusal(binary,target,case,run,changed)

    binary = install/"bin/fv1d"
    examples = install/"share/cfdlean/f9"
    for name,status in (("equality",0),("over-budget",2)):
        case = examples/f"f9-reconstruction-blend-outlet-{name}.json"
        run = target/case.stem
        record = invoke(binary,target,case,"--output",run,status=status)
        if status:
            assert (record["reason"],record["fe_label"],record["cell"],record["incidence"]) == (
                "entropy-budget-exceeded",0,7,None)
            assert not (run/"f9-trace.json").exists()
        else:
            assert record["status"]=="complete"
            assert invoke(binary,target,case,"--f9-verify",run)["status"]=="verified"
            _,trace = full_receipt(binary,target,case,run)
            check_trace(json.loads(case.read_bytes()),trace)
            face = trace["run"]["steps"][0]["stages"][0]["reconstruction_blend"]["boundary"][1]
            assert face["direct_charge"]["identity_id"]=="zero-direct-charge"
            assert bound(face["direct_charge"])==(0,0)


def check_mixed_gauss(install,target):
    from check_f9_affine_open import full_receipt
    from check_f9_installed import invoke
    target.mkdir(parents=True,exist_ok=True)
    records = {}
    binary = install/"bin/fv2d"
    for name,config in mixed_gauss_cases():
        path = install/"share/cfdlean/f9"/f"{name}.json"
        run = target/name
        flags = ("--f9-spatial",) if config["evidence"]["kind"]=="f9-spatial-v1" else ()
        assert invoke(binary,target,path,*flags,"--output",run)["status"]=="complete"
        assert invoke(binary,target,path,"--f9-verify",run)["status"]=="verified"
        native,full = full_receipt(binary,target,path,run)
        check_weak_seed_trace(config,full["run"])
        visit = full["run"]["steps"][0]["stages"][0]["reconstruction_blend"]
        check_trial_prefix(visit)
        low,high = ([node["regime"] for node in visit["boundary"][0][choice]["node_records"]]
                    for choice in ("low","high"))
        assert low==["subsonic-outflow"]*3 and high==["subsonic-inflow","subsonic-outflow","subsonic-outflow"]
        rejected = [t for t in visit["trials"] if t["status"]=="illegal-fractional-regime"]
        assert rejected and all(t["reason"]=="illegal-fractional-regime" for t in rejected)
        for trial in rejected:
            location = trial["comparison"]["location"]
            assert location=={"face":0,"node":0,"patch":"west"}
        assert Fraction(visit["boundary"][0]["factor"])==0
        records[name] = dict(case_sha256=digest_path(path),executable_sha256=digest_path(binary),
                             trace_sha256=native["trace_sha256"],reason="illegal-fractional-regime",
                             branch_low=low,branch_high=high)
    (target/"receipt.json").write_bytes(canonical(records))
    return records


def check_located_refusals(install,target):
    from check_f9_installed import invoke
    target.mkdir(parents=True,exist_ok=True)
    records = {}
    fixtures = install/"share/cfdlean/f9"
    for name, config, face, earlier in refusal_cases():
        binary = install/"bin"/f"fv{config['schema_version']}d"
        options = ("--f9-spatial",) if config["evidence"]["kind"]=="f9-spatial-v1" else ()
        path = fixtures/f"{name}.json"
        negative = target/name
        receipt = invoke(binary,target,path,*options,"--output",negative,status=2)
        assert not negative.exists()
        assert receipt["reason"]=="missing-inflow-data" and receipt["external"],receipt
        assert (receipt["incidence"],receipt["node"],receipt["step"],receipt["fe_label"])==(face,0,0,0),receipt
        if not records:
            sidecar = target / "refusal.json"
            command = [str(binary), "--case", str(path), *options, "--output", str(negative),
                       "--f9-refusal-evidence"]
            plain = canonical(receipt) + b"\n"
            result = subprocess.run([*command, str(sidecar)], cwd=target, capture_output=True, timeout=600)
            assert (result.returncode, result.stdout, result.stderr) == (2, plain, b"")
            report = json.loads(sidecar.read_bytes())
            payload = report["refusal_evidence"]
            assert report["kind"] == "f9-refusal-evidence-v1" and report["guarantee"] is False
            assert report["refusal_evidence_sha256"] == sha256(canonical(payload)).hexdigest()
            assert payload["case_sha256"] == digest_path(path)
            assert payload["executable_sha256"] == digest_path(binary) and decoded(payload["time_word"]) == 0
            assert payload["site"] == {"kind": "boundary", "face": face, "node": 0}
            assert payload["pair"] is None
            rejected = target / "sidecar-as-trace"
            rejected.mkdir()
            (rejected / "f9-trace.json").write_bytes(sidecar.read_bytes())
            assert invoke(binary, target, path, "--f9-verify", rejected, status=2)["reason"] == "f9-report-schema"
            occupied = target / "occupied-parent"
            occupied.write_bytes(b"keep")
            bad = occupied / "report.json"
            result = subprocess.run([*command, str(bad)], cwd=target, capture_output=True, timeout=600)
            assert (result.returncode, result.stdout) == (2, plain)
            assert b"f9-refusal-evidence:" in result.stderr and occupied.read_bytes() == b"keep"
            assert not negative.exists() and not Path(str(sidecar) + ".part").exists()
        original = None
        if earlier:
            original = invoke(binary,target,fixtures/f"{name}.earlier.json",*options,
                              "--output",target/(name+".earlier"),status=2)
            assert original["reason"]=="stagnant-open" and original["incidence"]==0,original
        records[name] = {"case_sha256":digest_path(path),"executable_sha256":digest_path(binary),
                         "reason":receipt,"earlier":original}
    (target/"receipt.json").write_bytes(canonical(records))
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=Path)
    parser.add_argument("trace", type=Path)
    args = parser.parse_args()
    case = json.loads(args.case.read_bytes())
    trace = json.loads(args.trace.read_bytes())
    assert trace["run"]["case_sha256"] == digest_path(args.case)
    print(json.dumps({"steps": check_trace(case, trace), "trace_sha256": digest_path(args.trace)}))


if __name__ == "__main__":
    main()
