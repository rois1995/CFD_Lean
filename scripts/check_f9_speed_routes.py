"""Recompute F7 evidence on the actual native F9 reconstructed pairs."""

import copy
import hashlib
import json
import math
from decimal import localcontext
from fractions import Fraction as Q
from functools import partial
from itertools import product

from check_f8_installed import conserved, exact_words, fields, flux_oracle, patch
from check_f9_installed import canonical, close, decoded, digest_path, invoke
from f7_matrix import check_bounds, pressure, transfers
from f9_executed_keys import executed_keys
from f9_smooth_contact import make_case


POLICIES = ("legacy", "endpoints", "wave-bound", "greedy")
ROWS = tuple(product((1,2),("muscl","weno-js5"),POLICIES))


def name_for(dimension, method, policy):
    return f"f9-speed-{dimension}d-{method}-{policy}"


def case_for(dimension, method, policy):
    config = make_case(dimension,8,method,"check",1/4096)
    if policy != "legacy":
        config["scheme"]["rusanov_speed"] = policy
    velocity = [1/4] if dimension == 1 else [1/4,1/8]
    variables = "x" if dimension == 1 else "x+y"
    phase = f"2*pi*({variables})"
    config["initial_condition"] = {"fields":fields(f"1+sin({phase})/32",f"1+cos({phase})/32",velocity)}
    config["boundary_condition"]["patches"] = [
        patch(rule["name"],"far-field",fields(1,1,velocity))
        for rule in config["boundary_condition"]["patches"]
    ]
    return config


def stage_cases(cases):
    for row in ROWS:
        (cases/f"{name_for(*row)}.json").write_bytes(canonical(case_for(*row)))


def decoded_pair(node, external, gamma):
    if not external:
        return (exact_words(node["left_words"]),exact_words(node["right_words"]),
                node["coefficient_word"],node["transfer_words"])
    actual = node["realized"]
    if actual["branch"] == "copy-owner":
        assert not actual["samples"]
        owner = exact_words(node["owner_words"])
        return owner, owner, actual["coefficient_word"], actual["transfer_words"]
    assert actual["branch"] == "far-field"
    samples = {sample["field"]:exact_words((sample["word"],))[0] for sample in actual["samples"]}
    right = conserved(samples["rho"],(samples["vx"],samples["vy"]),samples["p"],gamma)
    return exact_words(node["owner_words"]),right,actual["coefficient_word"],actual["transfer_words"]


def direct_rate(gamma, area, owner, branch, samples):
    area_squared = sum(component**2 for component in area)

    def wave(rho, normal_velocity, p):
        return abs(float(normal_velocity)) + math.sqrt(float(area_squared * gamma * p / rho))

    normal_velocity = sum(a * m for a, m in zip(area, owner[1:3], strict=True)) / owner[0]
    owner_rate = wave(owner[0], normal_velocity, pressure(gamma, owner))
    if branch not in {"subsonic-inflow", "supersonic-inflow"}:
        return owner_rate
    outside_velocity = normal_velocity if branch == "subsonic-inflow" else (
        area[0] * samples["vx"] + area[1] * samples["vy"])
    return max(owner_rate, wave(samples["rho"], outside_velocity, samples["p"]))


def check_stage(stage, mesh, gamma, policy, cfl_max, dt, *, require_noncontact=True):
    volumes = list(map(decoded,mesh["volumes"]))
    rates = [0.0]*len(volumes)
    coefficients = []
    noncontact = False
    for kind in ("interior","boundary"):
        external = kind=="boundary"
        for face in stage[kind]:
            area = exact_words(face["area_words"])
            reversed_normal = area < (0,0)
            outward = tuple(-q for q in area) if reversed_normal else area
            largest = 0.0
            integrated = [0.0]*4
            for node in face["nodes"]:
                selected = node["selection"]
                if external and node["realized"]["branch"] not in {"far-field", "copy-owner"}:
                    realized = node["realized"]
                    coefficient_word = realized["coefficient_word"]
                    a, = exact_words((coefficient_word,))
                    owner = exact_words(node["owner_words"])
                    samples = {sample["field"]: exact_words((sample["word"],))[0]
                               for sample in realized["samples"]}
                    branch = realized["branch"]
                    assert selected is None
                    close(float(a), direct_rate(gamma, area, owner, branch, samples), "direct boundary rate")
                    expected_flux = flux_oracle(gamma, area, owner, branch, samples, a)
                    transfer_words = realized["transfer_words"]
                else:
                    left,right,coefficient_word,transfer_words = decoded_pair(node,external,gamma)
                    noncontact |= abs(pressure(gamma,left)-pressure(gamma,right)) > Q(1,2**30)
                    a, = exact_words((coefficient_word,))
                    if policy=="legacy":
                        assert selected is None
                    else:
                        assert selected["coefficient_word"] == coefficient_word
                        normal = tuple(map(Q,selected["normal"]))
                        factor = Q(selected["face_factor"])
                        speed = Q(selected["effective_speed"])
                        assert factor > 0 and tuple(factor*v for v in normal) == outward
                        assert factor*speed == a
                        l,r = (right,left) if reversed_normal else (left,right)
                        with localcontext() as context:
                            context.prec = 85
                            check_bounds(gamma,normal,speed,l,r,selected["bounds"])
                        assert (selected["wave_seed"] is not None)==(policy!="endpoints")
                    expected_flux = transfers(gamma,area,a,left,right)
                largest = max(largest,float(a))
                actual = exact_words(transfer_words)
                for component,(value,expected) in enumerate(zip(actual,expected_flux,strict=True)):
                    close(float(value),float(expected),"actual Rusanov transfer coefficient")
                    integrated[component] += decoded(node["weight_word"])*float(value)
                coefficients.append(coefficient_word)
            close(decoded(face["rate_word"]),largest,"integrated face rate")
            for actual, expected in zip(map(decoded,face["transfer_words"]),integrated,strict=True):
                close(actual,expected,"integrated physical transfer")
            rates[face["owner"]["cell"]] += largest
            if not external:
                rates[face["neighbor"]] += largest
    if require_noncontact:
        assert noncontact
    cfl = dt*max(map(decoded,stage["cell_rate_words"]))
    assert cfl <= cfl_max
    for rate,volume,actual in zip(rates,volumes,stage["cell_rate_words"],strict=True):
        close(decoded(actual),rate/(2*volume),"stage rate uses the actual face coefficient")
    return coefficients


def check_install(install, target):
    grouped = {}
    for dimension,method,policy in ROWS:
        name = name_for(dimension,method,policy)
        work = target/name
        work.mkdir(parents=True)
        executable = install/"bin"/f"fv{dimension}d"
        case = install/"share/cfdlean/f9"/f"{name}.json"
        data = json.loads(case.read_bytes())
        output = work/"run"
        assert invoke(executable,work,case,"--output",output)["status"]=="complete"
        assert invoke(executable,work,case,"--f9-verify",output)["status"]=="verified"
        native = output/"f9-trace.json"
        original = native.read_bytes()
        trace = json.loads(original)
        run = trace["run"]
        stage, = run["steps"][0]["stages"]
        coefficients = check_stage(stage,run["mesh"],Q(data["model"]["gamma"]),policy,
                                   data["time"]["cfl_max"],data["time"]["dt"])
        grouped.setdefault((dimension,method),{})[policy] = coefficients
        checked = ["realized-transfer"]
        if policy=="greedy":
            checked.append("changed-trace-word")
            altered = copy.deepcopy(trace)
            node = altered["run"]["steps"][0]["stages"][0]["interior"][0]["nodes"][0]
            node["selection"]["coefficient_word"] = "0"
            altered["trace_sha256"] = hashlib.sha256(canonical(altered["run"])).hexdigest()
            try:
                native.write_bytes(canonical(altered))
                assert invoke(executable,work,case,"--f9-verify",output,status=2)["reason"]=="f9-stage-ledger-mismatch"
            finally:
                native.write_bytes(original)
        receipt={"case":name,"case_sha256":digest_path(case),"executable_sha256":digest_path(executable),
                 "trace_sha256":trace["trace_sha256"],"executed_selectors":executed_keys(data,trace,decoded),
                 "checked_controls":checked}
        (work/"receipt.json").write_bytes(canonical(receipt))
    for policies in grouped.values():
        assert len({tuple(policies[name]) for name in ("endpoints","wave-bound","greedy")})==3
    outside = target/"speed-domain-refusals"
    outside.mkdir()
    for dimension,policy in product((1,2),("wave-bound","greedy")):
        executable = install/"bin"/f"fv{dimension}d"
        config = case_for(dimension,"muscl",policy)
        config["model"]["gamma"] = 7/4
        case = outside/f"{dimension}d-{policy}.json"
        case.write_bytes(canonical(config))
        result = invoke(executable,outside,case,"--output",outside/"refused",status=2)
        assert result["reason"] == "wave-bound-gamma"
        assert not (outside/"refused/f9-trace.json").is_file()
        (outside/f"{case.stem}-receipt.json").write_bytes(canonical(result))
