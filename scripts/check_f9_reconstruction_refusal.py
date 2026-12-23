"""Audit the A19 reconstruction budget operands and the twelve installed controls."""

from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
from subprocess import TimeoutExpired
from time import monotonic
from traceback import format_exc

from check_f8_installed import audit_eta, audit_pair, audit_sum, decode, exact_words, word
from check_f9_epo import nodal_terms, normal_momentum
from check_f9_installed import (
    RECONSTRUCTION_BUDGET_REFUSAL_KIND, canonical, digest_path, reconstruction_budget_cases,
)
from check_f9_mean_budget import admissible, audit_operands, expected_line_incidence, native_command, sign
from f9_muscl_activity import round_binary64


def check_pinned_line(case, observation, dt, volume, exact_volume):
    mesh = case["mesh"]
    assert mesh["left"] == 0 and mesh["right"] == 1 and mesh["cells"] == 8
    grading = mesh["grading"]
    kind = grading["kind"]
    if kind == "widths":
        widths = list(map(Q, grading["values"]))
    elif kind == "map":
        nodes = [Q(i, 8) for i in range(9)]
        if grading["expression"] != "xi":
            assert grading["expression"] == "(xi+xi^2)/2"
            nodes = [(x+x*x)/2 for x in nodes]
        widths = [v-u for u, v in zip(nodes[:-1], nodes[1:], strict=True)]
    else:
        assert kind == "geometric"
        ratio = Q(grading["ratio"])
        assert ratio in (1, Q(9,8))
        sums, power = [Q(0)], Q(1)
        for _ in range(8):
            sums.append(round_binary64(sums[-1]+power))
            power = round_binary64(power*ratio)
        nodes = [round_binary64(value/sums[-1]) for value in sums[:-1]] + [Q(1)]
        widths = [round_binary64(v-u) for u, v in zip(nodes[:-1], nodes[1:], strict=True)]
    assert exact_volume == widths[observation["cell"]]/sum(widths) > 0
    assert volume == round_binary64(exact_volume) and dt > 0
    if "dt" in case["time"]:
        assert dt == Q(case["time"]["dt"])
    if "final_time" in case["time"]:
        assert dt <= Q(case["time"]["final_time"])


def direct_charge(gamma, area, anchor, transfer):
    return audit_sum(((1, audit_pair(gamma, anchor, transfer)),),
                     -(gamma-1)*normal_momentum(anchor, area))


def pair_charge(gamma, area, anchor, transfer, nodes):
    assert nodes
    if all(node["kind"] == "direct" for node in nodes):
        return direct_charge(gamma, area, anchor, transfer)
    terms = []
    for node in nodes:
        normal = tuple(map(Q, node["area"]))
        weight = Q(node["weight"])
        assert normal == area and weight > 0
        if node["kind"] == "direct":
            terms.append((weight, direct_charge(gamma, area, anchor, tuple(map(Q, node["transfer"])))))
        else:
            assert node["kind"] == "paired"
            left, right = (exact_words(node["native"][f"{side}_words"]) for side in ("left", "right"))
            assert left == tuple(map(Q, node["left"])) and right == tuple(map(Q, node["right"]))
            rate, native_weight = exact_words((node["native"]["coefficient_word"], node["native"]["weight_word"]))
            assert native_weight == weight and rate == Q(node["coefficient"]) > 0
            assert admissible(gamma, left) and admissible(gamma, right)
            terms.extend(nodal_terms(gamma, area, weight, rate, left, right))
    return audit_sum(terms)


def audit_checked_cell(case, refusal, observation):
    assert observation["dimension"] == 1 and observation["cell"] == refusal["cell"]
    comparison = observation["comparison"]
    assert comparison["cell"] == refusal["cell"] and comparison["stage_label"] == refusal["fe_label"]
    assert comparison["reason"] == refusal["reason"]
    after = exact_words(observation["output_words"])
    gamma = Q(case["model"]["gamma"])
    if refusal["reason"] == "inadmissible-blended-update":
        assert "incidences" not in observation
        return {"decision": "inadmissible-update", "exact_admissible": admissible(gamma, after)}

    assert admissible(gamma, after) and gamma == Q(observation["gamma"])
    cell, mesh = observation["cell"], case["mesh"]
    dt, volume = exact_words((observation["dt_word"], observation["native_volume_word"]))
    exact_volume = Q(observation["exact_volume"])
    check_pinned_line(case, observation, dt, volume, exact_volume)
    mean = exact_words(observation["input_words"])
    points = list(map(exact_words, observation["sample_words"]))
    weights = list(map(Q, observation["sample_weights"]))
    assert len(points) == len(weights) and sum(weights) == 1 and all(w > 0 for w in weights)
    assert all(admissible(gamma, point) for point in (mean, *points))
    moment = [sum(w*x for w,x in zip(weights, column, strict=True)) - base
              for column,base in zip(zip(*points, strict=True),mean,strict=True)]
    entropy_mean = audit_eta(gamma, [1], [mean])
    allowance = (Q(0), Q(0)) if all(point == mean for point in points) else audit_sum((
        (1, audit_eta(gamma, weights, points)), (-1, entropy_mean), (-1, audit_pair(gamma, mean, moment)),
    ))
    factors = list(map(Q, observation["factors"]))
    assert observation["factors_sha256"] == sha256(canonical(observation["factors"])).hexdigest()
    assert observation["inside_count"] == mesh["cells"]-1
    assert len(factors) == observation["inside_count"]+2 and all(0 <= f <= 1 for f in factors)
    locations = [(row["kind"], row["face"], row["incoming"]) for row in observation["incidences"]]
    assert locations == expected_line_incidence(cell, mesh["cells"])
    native_sum, charges, active = [0.0]*4, [], []
    for face in observation["incidences"]:
        area = tuple(map(Q, face["area"]))
        face_id = face["face"]
        if face["kind"] == "interior":
            assert (face["owner"], face["neighbor"]) == (face_id, face_id+1) and area == (1, 0)
            factor = factors[face_id]
        else:
            assert face["owner"] == cell and area == (2*face_id-1, 0)
            assert face["patch"] == case["mesh"]["patches"][face_id]
            factor = factors[observation["inside_count"]+face_id]
        active.append(factor)
        assert Q(face["factor"]) == factor
        direction = -1 if face["incoming"] else 1
        transfer_words = face["applied_transfer_words"]
        applied = exact_words(transfer_words)
        for k, transfer in enumerate(map(decode, transfer_words)):
            native_sum[k] = native_sum[k] - transfer if face["incoming"] else native_sum[k] + transfer
        anchor = tuple(map(Q, face["anchor"]))
        assert admissible(gamma, anchor)
        endpoints = {side: tuple(map(Q, face[f"{side}_transfer"])) for side in ("low","high")}
        if factor in (0, 1):
            assert applied == endpoints["low" if factor == 0 else "high"]
        all_direct = {side: all(node["kind"]=="direct" for node in face[f"{side}_nodes"])
                      for side in endpoints}
        if (factor == 0 and all_direct["low"]) or (factor == 1 and all_direct["high"]) or all(all_direct.values()):
            charge = direct_charge(gamma, area, anchor, applied)
        else:
            charge = audit_sum((weight, pair_charge(gamma, area, anchor, endpoints[side], face[f"{side}_nodes"]))
                               for weight,side in ((1-factor,"low"),(factor,"high")) if weight)
        charges.append((direction,charge))
    reproduced = [word(decode(x) - float(dt/volume)*net) for x,net in
                  zip(observation["input_words"], native_sum, strict=True)]
    # The native division is rounded before multiplying by the incident sum.
    assert reproduced == observation["output_words"]
    unbudgeted = audit_sum(((1, audit_eta(gamma,[1],[after])), (-1, entropy_mean),
                            (dt/exact_volume, audit_sum(charges))))
    residual = audit_sum(((1, unbudgeted), (-1, allowance)))
    native_interval = comparison["budget_residual"]
    precision = comparison["witness"]["precision_bits"]
    assert precision in (160, 320, 640, 1024)
    if refusal["reason"] == "interval-inconclusive-entropy-budget":
        assert precision == 1024
    if observation["decision"] == "evaluation-error-at-cap":
        assert native_interval is None and refusal["reason"] == "interval-inconclusive-entropy-budget"
    else:
        lo, hi = Q(native_interval["lower"]), Q(native_interval["upper"])
        assert lo <= residual[1] and residual[0] <= hi and lo <= hi
        if observation["decision"] == "positive":
            assert refusal["reason"] == "entropy-budget-exceeded" and sign(residual) == "positive" and lo > 0
        else:
            assert observation["decision"] == "interval-touches-zero-at-cap" and lo <= 0 < hi
    site = observation["budget_site"]
    if site == "reconstruction-constant-low":
        assert not any(factors) and all(point==mean for point in points)
    elif site in {"reconstruction-high-unavailable", "reconstruction-search-baseline"}:
        assert not any(factors) and observation["decision"] != "positive", "zero-factor inconsistency"
    else:
        assert site == "reconstruction-selected" and any(factors) and any(active), "cell-local zero-factor inconsistency"
    return {"decision": observation["decision"], "allowance": allowance,
            "unbudgeted": unbudgeted, "residual": residual}


def diagnose(case_path, binary, sidecar, expected):
    value = json.loads(sidecar.read_bytes())
    assert set(value) == {"kind", "schema_version", "guarantee", "refusal_evidence", "refusal_evidence_sha256"}
    assert value["kind"] == RECONSTRUCTION_BUDGET_REFUSAL_KIND and value["schema_version"] == 1
    assert value["guarantee"] is False
    payload = value["refusal_evidence"]
    assert set(payload) == {"profile", "case_sha256", "executable_sha256", "time_word", "refusal", "site",
                            "pass", "branch", "pair", "reconstruction_budget"}
    assert value["refusal_evidence_sha256"] == sha256(canonical(payload)).hexdigest()
    assert digest_path(case_path) == payload["case_sha256"] == expected["case_sha256"]
    assert digest_path(binary) == payload["executable_sha256"]
    assert payload["profile"] == expected["profile"] and payload["pair"] is None
    refusal = payload["refusal"]
    frozen = expected["expected_native"]
    assert refusal == {k:v for k,v in frozen.items() if k not in {"kind","guarantee","schema_version"}} | {
        "exit_code":expected["historical_exit"],
    }
    assert exact_words([payload["time_word"]]) == (Q(0),)
    observation = payload["reconstruction_budget"]
    site = observation["budget_site"]
    assert site in {"reconstruction-low-weak", "reconstruction-constant-low", "reconstruction-high-unavailable",
                    "reconstruction-search-baseline", "reconstruction-selected"}
    case = json.loads(case_path.read_bytes())
    if site == "reconstruction-low-weak":
        # At the pinned first visit x=t=0 on the west boundary.
        west = case["boundary_condition"]["patches"][0]["fields"]
        assert west["rho"] == "1+((x-(2)*t)+(x-(2)*t)*(x-(2)*t))/16"
        west["rho"] = 1
        checked = audit_operands(case, refusal, observation, grid_check=check_pinned_line, site=site)
        assert checked["signs"]["native_residual"] == "positive"
    else:
        checked = audit_checked_cell(case, refusal, observation)
    return {"site": site, "first_cell": observation["cell"], "checked": checked}


def reject_mutations(case, binary, sidecar, expected, target):
    value = json.loads(sidecar.read_bytes())
    def change_incidence(body):
        body["reconstruction_budget"]["incidences"][0]["incoming"] ^= True
    def change_words(body):
        body["reconstruction_budget"]["sample_words"][0][0] = word(100.0)
    edits = [
        lambda body: body.update(profile="f9-spatial-v1"),
        lambda body: body.update(executable_sha256="0"*64),
        lambda body: body["reconstruction_budget"].update(budget_site="unknown-site"),
        change_incidence, change_words,
    ]
    if "factors" in value["refusal_evidence"]["reconstruction_budget"]:
        edits += [
            lambda body: body["reconstruction_budget"]["incidences"][0].update(factor="1/2"),
            lambda body: body["reconstruction_budget"].update(factors_sha256="0"*64),
        ]
    for i, edit in enumerate(edits):
        mutated = deepcopy(value)
        edit(mutated["refusal_evidence"])
        mutated["refusal_evidence_sha256"] = sha256(canonical(mutated["refusal_evidence"])).hexdigest()
        path = target / f"bad-operands-{i}.json"
        path.write_bytes(canonical(mutated))
        try:
            diagnose(case, binary, path, expected)
        except (AssertionError, KeyError, ValueError):
            continue
        raise AssertionError(f"reconstruction diagnostic accepted mutation {i}")


def check_install(install, target):
    binary = install / "bin/fv1d"
    fixtures = install / "share/cfdlean/f9"
    cases = reconstruction_budget_cases()
    for name, (digest, _) in cases.items():
        assert digest_path(fixtures / f"{name}.json") == digest
    target.mkdir(parents=True)
    (target / "fv1d.sha256").write_text(digest_path(binary)+"\n")
    timings_log = target / "timings.jsonl"

    def note_timing(fixture, command, start):
        elapsed = {"fixture":fixture, "command":command, "wall_seconds":monotonic()-start}
        with timings_log.open("a") as stream:
            stream.write(json.dumps(elapsed)+"\n")

    def invoke(work, args, expected_exit, name):
        start = monotonic()
        try:
            return native_command(binary, work, args, expected_exit, name)
        except TimeoutExpired as exc:
            (work / f"{name}.stdout").write_bytes(exc.stdout or b"")
            (work / f"{name}.stderr").write_bytes(exc.stderr or b"")
            raise
        finally:
            note_timing(work.name, name, start)

    def audit_refusal(work, case, sidecar, pin, plain, recorded):
        assert plain is not None and plain == recorded
        assert sha256(recorded).hexdigest() == pin["historical_stdout_sha256"]
        start = monotonic()
        try:
            result = diagnose(case, binary, sidecar, pin)
            (work/"independent-reconstruction-budget.json").write_text(json.dumps(result, indent=2, default=str)+"\n")
            reject_mutations(case, binary, sidecar, pin, work)
        finally:
            note_timing(work.name, "independent-audit", start)

    def check_replay(work, case, flags):
        assert json.loads(invoke(work, ("--case",case,"--f9-verify",flags), 0, "replay"))["status"] == "verified"

    def check_exclusion(work, case, sidecar):
        wrong = work / "sidecar-as-trajectory"
        wrong.mkdir()
        (wrong/"f9-trace.json").write_bytes(sidecar.read_bytes())
        assert json.loads(invoke(work, ("--case",case,"--f9-verify",wrong), 2, "wrong-report"))["reason"] == "f9-report-schema"

    discrepancies = 0
    for name, (_, pin) in cases.items():
        case = fixtures / f"{name}.json"
        work = target / name
        work.mkdir()
        off, on = work / "flag-off", work / "flag-on"
        sidecar = work / "refusal.json"
        expected_exit = pin.get("historical_exit", 0)
        deviations = {}

        def attempt(label, check, *args):
            try:
                return check(*args)
            except (AssertionError, LookupError, TypeError, ValueError, ArithmeticError, OSError, TimeoutExpired):
                deviations[label] = format_exc()
                (work / "discrepancies.json").write_text(json.dumps(deviations, indent=2)+"\n")
                return None

        plain = attempt("flag-off", invoke, work, ("--case",case,"--output",off), expected_exit, "flag-off")
        recorded = attempt("flag-on", invoke, work,
                           ("--case",case,"--output",on,"--f9-refusal-evidence",sidecar), expected_exit, "flag-on")
        if expected_exit == 0:
            def check_parity():
                assert plain is not None and recorded is not None and not sidecar.exists()
                assert (off/"f9-trace.json").read_bytes() == (on/"f9-trace.json").read_bytes()
            attempt("trace-parity", check_parity)
            if recorded is not None:
                attempt("replay", check_replay, work, case, on)
        else:
            attempt("refusal-audit", audit_refusal, work, case, sidecar, pin, plain, recorded)
            if pin["producer"] == "map-identity":
                attempt("wrong-report", check_exclusion, work, case, sidecar)
        discrepancies += len(deviations)
    if discrepancies:
        raise ValueError(f"{discrepancies} A19 checks remain open in {target}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--install", type=Path, required=True)
    parser.add_argument("--evidence", type=Path, required=True)
    args = parser.parse_args()
    check_install(args.install.resolve(), args.evidence.resolve())
