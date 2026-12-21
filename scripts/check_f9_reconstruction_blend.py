"""Independent decoded-word oracle for the reconstruction-budget blend."""

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

from check_f9_installed import canonical, decoded, digest_path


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


def stage_check(case, step, stage, mesh):
    visit = stage["reconstruction_blend"]
    assert visit["schema_version"] == 1 and visit["requested"] == CORRECTION
    assert visit["time_word"] == stage["time_word"] and visit["dt_word"] == step["dt_word"]
    gamma = Fraction(decoded(visit["gamma_word"]))
    assert gamma == Fraction(case["model"]["gamma"])
    means, after = cell_check(gamma, stage, visit)
    outgoing = [(Fraction(0), Fraction(0)) for _ in means]
    patch_bounds = {}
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
                if direct is not None:
                    u = means[face["owner"]["cell"]]
                    area = tuple(Fraction(decoded(w)) for w in face["area_words"])
                    flux = state(face["applied_transfer_words"])
                    rho, mx, my, energy = map(dec, u)
                    pressure = dec(gas_pressure(gamma, u))
                    speed = (mx*dec(area[0])+my*dec(area[1]))
                    gas = dec(gamma)
                    internal = (mx*mx+my*my)/(2*rho)
                    slope = (gas-1)/pressure
                    v = (gas - pressure.ln() + gas*rho.ln() - slope*internal,
                         slope*mx, slope*my, -slope*rho)
                    expected = sum(q*dec(f) for q,f in zip(v,flux,strict=True)) - (gas-1)*speed
                    encloses(direct, expected)
            for i, sign in owners:
                a, b = outgoing[i]
                outgoing[i] = (a+lo, b+hi) if sign > 0 else (a-hi, b-lo)
    evidence = visit["endpoint_speed_evidence"]
    verified = {(v["endpoint"], v["location"], v["face"], v["node"]) for v in evidence}
    assert len(evidence) == len(verified) and verified == seen
    h = Fraction(decoded(step["dt_word"]))
    for i, ((lo, hi), row) in enumerate(zip(outgoing, visit["cells"], strict=True)):
        mass = Fraction(decoded(mesh["volumes"][i]))
        increment = entropy(gamma, after[i]) - entropy(gamma, means[i])
        interval = (increment+dec(h*lo/mass), increment+dec(h*hi/mass))
        recorded = tuple(map(dec, bound(row["unbudgeted_residual"])))
        assert max(recorded[0],interval[0]) <= min(recorded[1],interval[1])+Decimal("1e-360")
    for patch in visit["patches"]:
        lo, hi = patch_bounds[patch["patch"]]
        a, b = bound(patch["paired_entropy"])
        assert a <= lo <= hi <= b


def check_trace(case, trace):
    run = trace["run"]
    assert run["correction"] == CORRECTION
    assert sha256(canonical(run)).hexdigest() == trace["trace_sha256"]
    with localcontext() as context:
        context.prec = 400
        for step in run["steps"]:
            for stage in step["stages"]:
                if stage["kind"] == "forward":
                    stage_check(case, step, stage, run["mesh"])
                else:
                    assert stage["combination_entropy_check"]["label"] == stage["label"]
            assert "reconstruction_blend_total" in step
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


def stage_cases(cases):
    for name, case in example_cases():
        (cases/f"{name}.json").write_bytes(canonical(case))


def check_installed(install, target):
    from check_f9_installed import invoke
    target.mkdir(parents=True, exist_ok=True)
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
            stage = trace["run"]["steps"][0]["stages"][0]
            del stage["reconstruction_blend"]["cells"][0]["mean_correction"]
        else:
            expanded_dir = target/(name+"-expanded")
            assert invoke(binary,target,case,"--f9-verify",run,"--f9-expand-step","0","--output",expanded_dir)["status"] == "verified"
            expanded = json.loads((expanded_dir/"f9-expanded-step.json").read_bytes())
            with localcontext() as context:
                context.prec = 400
                for visit in expanded["step"]["stages"]:
                    if visit["kind"] == "forward":
                        stage_check(config, expanded["step"], visit, trace["run"]["mesh"])
            stage = trace["run"]["steps"][0]["stages"][0]
            stage["regenerated_stage_sha256"] = "0"*64
        trace["trace_sha256"] = sha256(canonical(trace["run"])).hexdigest()
        try:
            native.write_bytes(canonical(trace))
            refused = invoke(binary, target, case, "--f9-verify", run, status=2)
            assert refused["reason"] == "f9-stage-ledger-mismatch"
        finally:
            native.write_bytes(original)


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
