"""Measure the frozen supplementary discontinuity control on an installed package."""

import argparse
from copy import deepcopy
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import subprocess

from check_f8_installed import conserved, word
from check_f9_installed import TOL, canonical, decoded, digest_path
from check_f9_reconstruction_blend import CORRECTION, bound, check_trace, mixed_gauss_cases, require_mutation_refusal


STEPS = {"contact": ("density", "5/4", "3/4"), "pressure-step": ("pressure", "5/4", "3/4"),
         "velocity-step": ("velocity", "3/8", "1/8")}
METHODS = ("muscl", "weno-js5")


def scheme(method):
    return {"reconstruction": method, "correction": CORRECTION} | (
        {"limiter": "vanleer"} if method == "muscl" else {})


def cases(source):
    original = json.loads((source / "f9-periodic-line.json").read_bytes())
    original.pop("exact_solution", None)
    original["time"] = {"dt": 1/256, "integrator": "fe", "policy": "fixed", "steps": 1, "cfl_max": 1/4}
    for (name, (field, left, right)), method in product(STEPS.items(), METHODS):
        base = deepcopy(original)
        base["scheme"] = scheme(method)
        base["initial_condition"].update(density="1", pressure="1", velocity="1/4")
        for twin in (False, True):
            config = deepcopy(base)
            config["initial_condition"][field] = left if twin else f"if x < 1/2 then {left} else {right}"
            stem = f"1d-{name}-{method}"
            yield stem + ("-twin" if twin else ""), config
    for (name, dimension), method in product((("f9-periodic-line",1),("f9-periodic-affine",2)),METHODS):
        case = json.loads((source / f"{name}.json").read_bytes())
        case.pop("exact_solution", None)
        case["initial_condition"] = {"density":"5/4", "pressure":"1",
            "velocity":"1/4" if dimension==1 else ["1/4","1/8"], "sampling":{"kind":"center"}}
        case["scheme"] = scheme(method)
        case["time"] = {"integrator":"fe", "policy":"fixed", "dt":1/4096, "steps":1, "cfl_max":1/8}
        yield f"{dimension}d-uniform-nonzero-{method}", case
    for dimension, method in product((1, 2), METHODS):
        original = json.loads((source / f"f9-blend-overdraw-{dimension}d.json").read_bytes())
        original["scheme"] = scheme(method)
        yield f"{dimension}d-historical-overdraw-{method}", original
    for name, base in mixed_gauss_cases():
        if base["evidence"]["kind"] != "f9-stage-v1":
            continue
        for threshold, axis in product((4, 7), ("x", "y")):
            config = deepcopy(base)
            words = []
            for i, vector in enumerate(base["initial_condition"]["words"]):
                rho, momentum, _, _ = map(decoded, vector)
                index = i % 8 if axis == "x" else i // 8
                density = 5/4 if index >= threshold else rho
                words.append(list(map(word, conserved(density, [momentum/rho, 0], 1, 1.5))))
            config["initial_condition"] = {"words": words}
            yield f"{name}-{threshold}-{axis}", config


def projected_case(base, field, left_value, right_value, left_fraction):
    gamma = Fraction(7, 5)
    left = {"density": Fraction(1), "velocity": Fraction(1,4), "pressure": Fraction(1)}
    right = left.copy()
    left[field], right[field] = Fraction(left_value), Fraction(right_value)

    def conservative(primitive):
        return conserved(primitive["density"], [primitive["velocity"]], primitive["pressure"], gamma)

    average = tuple(left_fraction*x + (1-left_fraction)*y for x,y in
                    zip(conservative(left),conservative(right),strict=True))
    rho, momentum, energy = average
    projected = {"density":rho, "velocity":momentum/rho,
                 "pressure":(gamma-1)*(energy-momentum*momentum/(2*rho))}
    case = deepcopy(base)
    condition = case["initial_condition"]
    for field in ("density","velocity","pressure"):
        condition[field] = f"if x < 1/2 then ({left[field]}) else if x < 5/8 then ({projected[field]}) else ({right[field]})"
    return case, average


def projected_witnesses(source):
    for (name,(field,left,right)), method in product(STEPS.items(),METHODS):
        template = json.loads((source / f"f9-discontinuity-1d-{name}-{method}.json").read_bytes())
        for alpha in (Fraction(1,4), Fraction(1,2), Fraction(3,4)):
            case, average = projected_case(template,field,left,right,alpha)
            yield f"1d-{name}-{method}-cut-{alpha.numerator}-of-{alpha.denominator}", case, average


def stage_cases(source):
    for name, config in cases(source):
        (source / f"f9-discontinuity-{name}.json").write_bytes(canonical(config))
    for name, config, _ in projected_witnesses(source):
        (source / f"f9-discontinuity-{name}.json").write_bytes(canonical(config))


def stencil_control(trace):
    stage, = trace["run"]["steps"][0]["stages"]
    visit = stage["reconstruction_blend"]
    interior = visit["interior"]
    jump = {}
    for face in interior:
        owner = face["owner"]["cell"]
        neighbor = face["neighbor"]["cell"]
        if stage["input_words"][owner] != stage["input_words"][neighbor] and Fraction(face["factor"]) < 1:
            jump[face["face"]] = {owner, neighbor}
    decisions = []
    for trial in visit["trials"]:
        if trial["status"] != "violated":
            continue
        if trial["scope"] == "face":
            if trial["face"]["location"] != "interior" or trial["face"]["index"] not in jump:
                continue
            candidates = jump[trial["face"]["index"]]
        else:
            candidates = set.union(set(), *jump.values())
        row = trial["comparison"]["representative"]
        if row["cell"] not in candidates or row["witness"]["kind"] != "outward-interval":
            continue
        if bound(row["budget_residual"])[0] > 0:
            decisions.append(trial)
    faces = interior + visit["boundary"]
    active = any(Fraction(face["factor"]) > 0 and face["high"]["status"] == "available" and
                 any(abs(a-b) > TOL*max(1,abs(a),abs(b)) for a,b in zip(
                     map(decoded,face["applied_transfer_words"]),map(decoded,face["low"]["transfer_words"]),strict=True))
                 for face in faces)
    return {"violation_at_jump": bool(decisions), "active": active,
            "all_high": all(face["factor"] == "1/1" for face in faces),
            "jump_faces": sorted(jump), "decision_comparisons": decisions}


def run(package, target, expect_historical_negative=False):
    target.mkdir()
    outcomes = {}
    source = package / "share/cfdlean/f9"
    aligned = [(name, case, None) for name, case in cases(source)]
    projected = list(projected_witnesses(source))
    for name, case, average in aligned + projected:
        path = source / f"f9-discontinuity-{name}.json"
        if path.read_bytes() != canonical(case):
            raise ValueError(f"{path}: installed bytes differ from the frozen construction")
        output = target / name
        binary = package / "bin" / f"fv{case['schema_version']}d"
        command = [str(binary), "--case", str(path)]
        record = {"case_sha256": digest_path(path), "executable_sha256": digest_path(binary)}
        for action,args in (("capture",("--output",output)),("replay",("--f9-verify",output))):
            try:
                result = subprocess.run([*command,*args], cwd=target, capture_output=True,
                                        text=True, timeout=600, check=False)
                (target / f"{name}.{action}.log").write_text(result.stdout+result.stderr)
                record[action] = json.loads(result.stdout) | {"exit": result.returncode}
            except (subprocess.TimeoutExpired, ValueError) as error:
                record[action] = {"error": str(error)}
                break
            if result.returncode:
                break
        if record.get("replay",{}).get("status") == "verified":
            trace = json.loads((output / "f9-trace.json").read_bytes())
            record["trace_sha256"] = trace["trace_sha256"]
            try:
                assert trace["run"]["case_sha256"] == record["case_sha256"]
                assert trace["run"]["executable_sha256"] == record["executable_sha256"]
                check_trace(case,trace)
                record.update(stencil_control(trace))
                if average is not None:
                    words = trace["run"]["initial_words"][4]
                    row = [decoded(words[i]) for i in (0,1,3)]
                    expected = list(map(float,average))
                    assert all(abs(q-z) <= TOL*max(1,abs(q),abs(z)) for q,z in zip(row,expected,strict=True))
                    assert set(record["jump_faces"]) <= {3,4,7}
                    record["reference_projection"] = list(map(str,average))
                    record["projected_words"] = words
                if "-uniform-nonzero-" in name:
                    stage, = trace["run"]["steps"][0]["stages"]
                    rows = stage["reconstruction_blend"]["low_seed_check"]["cells"]
                    record["uniform_identity"] = (record["all_high"] and stage["input_words"]==stage["output_words"] and
                        all(row["zero_credit_residual"]["identity_id"]=="same-entropy-record" for row in rows))
            except (AssertionError, KeyError, ValueError) as error:
                record["independent_check_error"] = f"{type(error).__name__}: {error}"
        outcomes[name] = record
        (target / "outcomes.json").write_bytes(canonical(outcomes))
    accepted = []
    for name in (f"1d-{case}-{method}" for case,method in product(STEPS,METHODS)):
        witness = outcomes[name]
        twin = outcomes[name+"-twin"]
        if witness.get("violation_at_jump") and witness.get("active") and twin.get("all_high"):
            accepted.append(name)
    accepted_projection = []
    for name, _, _ in projected:
        witness = outcomes[name]
        twin = outcomes[name.split("-cut-",1)[0]+"-twin"]
        if (witness.get("reference_projection") and witness.get("violation_at_jump") and witness.get("active")
                and twin.get("all_high")):
            accepted_projection.append(name)
    uniform = [f"{d}d-uniform-nonzero-{m}" for d,m in product((1,2),METHODS)]
    uniform_failed = [k for k in uniform if not outcomes[k].get("uniform_identity")]
    (target / "discontinuity-gate.json").write_bytes(canonical(
        {"aligned_accepted": accepted, "projected_accepted": accepted_projection, "uniform_failed": uniform_failed}))
    if uniform_failed:
        raise ValueError(f"{len(uniform_failed)} nonzero uniform controls lacked exact cancellation")
    if expect_historical_negative:
        incomplete = [name for name, row in outcomes.items()
                      if row.get("capture", {}).get("status") != "complete"
                      or row["capture"].get("exit") != 0
                      or row.get("replay", {}).get("status") != "verified"
                      or row["replay"].get("exit") != 0
                      or "independent_check_error" in row
                      or "trace_sha256" not in row]
        if incomplete:
            raise ValueError(f"incomplete historical evidence: {', '.join(incomplete)}")
        if accepted or accepted_projection:
            raise ValueError("a historical case unexpectedly qualified under the original criterion")
        print(f"verified {len(outcomes)} historical cases; no witness under the original criterion")
        return
    if not accepted and not accepted_projection:
        raise ValueError("no periodic discontinuity met the frozen localized-limiting control")
    for name in accepted + accepted_projection:
        case = source / f"f9-discontinuity-{name}.json"
        directory = target / name
        trace = json.loads((directory / "f9-trace.json").read_bytes())
        stage, = trace["run"]["steps"][0]["stages"]
        face = next(f for f in stage["reconstruction_blend"]["interior"]
                    if f["face"] in outcomes[name]["jump_faces"])
        face["factor"] = "1/1"
        require_mutation_refusal(package/"bin/fv1d",target,case,directory,trace)
        (target / f"{name}.altered-factor.json").write_bytes(canonical(trace))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--install", type=Path, required=True)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--expect-historical-negative", action="store_true",
                        help="require complete replay and retain the original negative conclusion")
    args = parser.parse_args()
    run(args.install.resolve(), args.evidence.resolve(), args.expect_historical_negative)
