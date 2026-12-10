"""Replay the C2m guarantees through the registered fv1d executable."""
import argparse
from copy import deepcopy
from fractions import Fraction as Q
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from e1im_case_fixtures import burgers
from e1w_b_burgers_oracle import exact_step
from u5_shadow_burgers_oracle import DX, DT, GRID, INITIAL, observations

ROOT = Path(__file__).resolve().parents[2]
INTERVAL = {"precision": 80, "width_budget": "1/262144", "error_budget": "1/262144"}
SHADOW = {"precision": 32, "budget": "1/262144", "norm": "weighted-l1", "producer": "internal"}
BASELINE = ROOT / "evidence/CONTRACTS/c2m-legacy-replay.json"
B, M, E, S = "burgers-dyadic", "burgers-muscl-dyadic", "euler-dyadic", "burgers-shadow"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def decoded(word):
    return Q(struct.unpack(">d", int(word).to_bytes(8, "big"))[0])


def fixture(method="fe", steps=4):
    return burgers(integrator=method, cells=4, steps=steps, cfl=0.125, reconstruction="first-order",
                   u="if x < 0.25 then -1 else if x < 0.5 then 0 else if x < 0.75 then 1 else 0.5")


def invoke(exe, revision, work, case, methods=None, flags=()):
    casefile = work / "case.json"
    casefile.write_text(json.dumps(case) + "\n")
    output = work / "output"
    if output.exists():
        shutil.rmtree(output)
    args = [str(exe), "--case", casefile.name, "--output", output.name, *flags]
    if methods is not None:
        request = work / "request.json"
        request.write_text(json.dumps({"schema_version": 1, "methods": methods}) + "\n")
        args += ["--guarantees", request.name]
    subprocess.run(args, cwd=work, env={**os.environ, "CFDLEAN_REVISION": revision}, check=True, stdout=subprocess.PIPE)
    j = json.loads((output / "run.json").read_bytes())
    require(j["revision"] == revision, "driver build revision")
    if methods is not None:
        g = j["guarantees"]
        require(g["request_sha256"] == digest(request) and g["request"]["methods"] == methods, "request provenance")
        require(g["claimed_build_revision"] == revision and g["executable_sha256"] == digest(exe), "executable provenance")
    return j


def legacy_observation(binary, revision, work, case, flags, candidate):
    manifest = invoke(binary, revision, work, case, flags=flags)
    if candidate:
        require(manifest.pop("guarantees")["results"] == {}, "no request issued evidence")
    require(manifest["revision"] == revision, "legacy revision")
    manifest["revision"] = "<build>"
    for key in ("certification", "trajectory_certification", "interval_trajectory_certification",
                "euler_interval_trajectory_certification"):
        cert = manifest.get(key, {})
        for field, value in (("claimed_build_revision", revision), ("executable_sha256", digest(binary))):
            if field in cert and cert[field] is not None:
                require(cert[field] == value, f"{key}.{field} differs from actual build")
                cert[field] = "<build>"
    files = {f.relative_to(work / "output").as_posix(): digest(f) for f in (work / "output").rglob("*")
             if f.is_file() and f.name != "run.json"}
    encoded = json.dumps(manifest, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()
    return {"run_json_sha256": hashlib.sha256(encoded).hexdigest(), "files": files}


def legacy_cases():
    gas = fixture(steps=1)
    gas["model"] = {"name": "euler", "gamma": 2}
    gas["initial_condition"] = {"sampling": {"kind": "center"}, "density": "1", "velocity": "0", "pressure": "1"}
    yield "burgers-fe", fixture(), ()
    yield "burgers-ssprk3-e1s", fixture("ssprk3"), ("--e1-budget", "1/16", "--e1s-budget", "1/16")
    yield "burgers-muscl-e1im", burgers("vanleer", cells=4, steps=1, cfl=0.125, u="0.5"), (
        "--e1i-budget", "1/16", "--e1i-width", "1/16")
    yield "euler-first-order-e1e", gas, ("--e1e-budget", "1/16", "--e1e-width", "1/16")
    yield "explicit-equal-widths", burgers("minmod", cells=8, grading={"kind": "widths", "values": [0.125]*8}), ()
    yield "burgers-weno", burgers(reconstruction="weno-js5"), ()
    yield "burgers-ssprk2", fixture("ssprk2"), ()
    adv = fixture(steps=1)
    adv["model"] = {"name": "advection", "velocity": 1}
    yield "advection-upwind", adv, ()
    gas["scheme"] = {"reconstruction": "muscl", "limiter": "minmod"}
    yield "euler-muscl", gas, ()


def legacy_matrix(binary, revision, work, candidate):
    return {name: legacy_observation(binary, revision, work, case, flags, candidate)
            for name, case, flags in legacy_cases()}


def check_common(exe, rev, work, method, external, fp2_majorants=None):
    oracle = observations(method, external)
    shadow = dict(SHADOW)
    if external:
        shadow.update(producer="external", initial_center=[str(int(x * GRID)) for x in INITIAL],
                      centers=[[str(v) for v in row] for row in oracle["centers"]])
    manifest = invoke(exe, rev, work, fixture(method), {B: INTERVAL, S: shadow, "a-priori": {}},
                      flags=("--e1i-budget", "1/262144", "--e1i-width", "1/262144"))
    g = manifest["guarantees"]
    require(manifest["interval_trajectory_certification"]["status"] == "out-of-scope", "legacy MUSCL scope changed")
    require(g["exact_real"]["legacy_refinement_ids"] == manifest["exact_real_refinement"], "refinement crosswalk")
    require(g["results"]["a-priori"]["status"] == "unavailable", "unqualified a priori bound")
    return check_common_evidence(g, method, external, fp2_majorants)


def check_common_evidence(g, method, external, fp2_majorants=None):
    oracle = observations(method, external)
    dyadic, checked = g["results"][B], g["results"][S]
    require(dyadic["status"] == checked["status"] == "accepted", "common trace was rejected")
    require(checked["stage_provenance"] == "reconstructed" and
            checked["producer"] == ("request" if external else "Shadow.produce"), "shadow provenance")
    fields = ("defect", "radius", "native_to_center", "weighted_l1_upper_bound")
    require([[r[k] for k in fields] for r in checked["prefixes"]] == oracle["prefixes"], "shadow report fields")
    require([[int(x) for x in frame] for frame in checked["centers"]] == oracle["centers"], "center words")
    require([[[int(x) for x in frame] for frame in step] for step in checked["stage_words"]] == oracle["words"],
            "stage words")
    require("agreement of native Float with Float.Model" in g["trust_assumptions"]
            and g["outside_provenance_scope"] == ["timestep choice", "accumulated time", "stopping rule"],
            "scope of native trust")
    trace = g["replay"]["steps"]
    old = g["replay"]["initial_words"]
    exact = list(map(Q, INITIAL))
    require(list(map(decoded, old)) == exact and decoded(g["replay"]["width_word"]) == DX, "initial data or width")
    fp2_bounds = None
    if fp2_majorants is not None:
        from fp2_fe_oracle import check_fixture

        fp2_bounds = check_fixture(*fp2_majorants, decoded(g["replay"]["width_word"]), DT,
                                   list(map(decoded, old)), [decoded(s["dt_word"]) for s in trace])
    errors = [Q(0)]
    for k, (s, stages) in enumerate(zip(trace, oracle["words"], strict=True), 1):
        require(s["prefix"] == k and s["input_words"] == old and list(map(int, s["output_words"])) == stages[-1],
                "callback binding")
        require(decoded(s["dt_word"]) == DT, "saved timestep")
        exact = exact_step(method, DX, DT, exact)
        old = s["output_words"]
        errors.append(DX * sum(abs(q - decoded(w)) for w, q in zip(old, exact, strict=True)))
    if method == "fe":
        require(errors == [0, 0, 0, 0, Q(27, 2**61)], "independent exact FE errors")
    comparison = []
    for k, (err, d, s) in enumerate(zip(errors, dyadic["prefixes"], checked["prefixes"], strict=True)):
        require(k == d["prefix"] == s["prefix"], "serialized prefix number")
        require(err <= Q(d["weighted_l1_upper_bound"]) == len(old)*DX*Q(d["componentwise_absolute_error"]),
                "dyadic bound in common norm")
        require(err <= Q(s["weighted_l1_upper_bound"]), "shadow bound in common norm")
        if fp2_bounds is not None:
            require(err <= fp2_bounds[k], f"FP2 bound missed exact error at prefix {k}")
            comparison.append({"prefix": k, "exact_error": str(err), "a_priori": str(fp2_bounds[k]),
                               "dyadic": d["weighted_l1_upper_bound"], "shadow": s["weighted_l1_upper_bound"]})
    return comparison


def reject(j, family, why, idx, **details):
    r = j["guarantees"]["results"][family]
    require(r == {"status": "rejected", "prefixes": [], "reason": why, "first_rejection": idx, **details},
            f"wrong rejection for {family}: {r}")


def replay(exe, rev, old=None, old_rev=None, compare_fp2=False):
    fp2_majorants = None
    comparison = {}
    if compare_fp2:
        probe = ROOT / "benchmarks/ReviewCases/FP2FEFixture.lean"
        output = subprocess.check_output(
            ["lake", "env", "lean", "-DwarningAsError=true", "--run", str(probe)], cwd=ROOT, text=True
        )
        fp2_majorants = tuple(map(Q, output.splitlines()))
    with tempfile.TemporaryDirectory(prefix="cfdlean-contracts-run-") as directory:
        work = Path(directory)
        for method in ("fe", "ssprk3"):
            for external in (False, True):
                prefixes = check_common(exe, rev, work, method, external, fp2_majorants if method == "fe" else None)
                if prefixes:
                    comparison["external" if external else "internal"] = prefixes
        case = fixture()
        reject(invoke(exe, rev, work, case, {S: SHADOW | {"norm": "linf"}}), S, "unsupported-norm", 0)
        reject(invoke(exe, rev, work, case, {B: INTERVAL | {"error_budget": "0"}}), B, "error-budget", 4)
        external = SHADOW | {"producer": "external", "initial_center": [int(x*GRID) for x in INITIAL],
                             "centers": deepcopy(observations("fe", True)["centers"])}
        extra = external | {"centers": external["centers"] + [external["centers"][-1]]}
        reject(invoke(exe, rev, work, case, {S: extra}), S, "extra-external-center-frame", 5,
               checker_reason="native/shape")
        reject(invoke(exe, rev, work, case, {B: INTERVAL | {"precision": 999999}}), B, "resource-limit", 0)
        external["centers"][0][0] = -GRID-1
        reject(invoke(exe, rev, work, case, {S: external}), S, "native/contraction-domain", 1)
        reject(invoke(exe, rev, work, fixture(steps=0), {B: INTERVAL, S: SHADOW}), B, "resource-limit", 0)
        cap = invoke(exe, rev, work, fixture(steps=257), {B: INTERVAL})["guarantees"]
        require(cap["results"][B]["first_rejection"] == 0 and not cap["replay"]["steps"], "planned allocation cap")
        long_case = fixture(steps=4097)
        long_case["output"] = {"snapshot_every": 4097}
        cap = invoke(exe, rev, work, long_case, {S: SHADOW})["guarantees"]
        require(cap["results"][S]["first_rejection"] == 0 and not cap["replay"]["steps"], "shadow allocation cap")
        below = Q(observations("fe", False)["prefixes"][-1][-1]) - Q(1, 2**62)
        reject(invoke(exe, rev, work, case, {S: SHADOW | {"budget": str(below)}}),
               S, "native/error-budget", 4)
        for limiter in ("minmod", "vanleer"):
            limited = burgers(limiter, cells=4, steps=1, cfl=0.125, u="0.5")
            j = invoke(exe, rev, work, limited, {M: INTERVAL, S: SHADOW})["guarantees"]
            require(j["results"][M]["status"] == "accepted" and j["results"][S]["status"] == "unavailable",
                    f"limiter eligibility {limiter}")
            require(j["results"][M]["selected_limiter"] == j["replay"]["selected_limiter"] == limiter
                    and j["replay"]["reconstruction"] == "muscl", f"limiter provenance {limiter}")
        gas = fixture(steps=1)
        gas["model"] = {"name": "euler", "gamma": 2}
        gas["initial_condition"] = {"sampling": {"kind": "center"}, "density": "1", "velocity": "0", "pressure": "1"}
        gas_result = invoke(exe, rev, work, gas, {E: INTERVAL})["guarantees"]
        require(gas_result["results"][E]["status"] == "accepted" and len(gas_result["replay"]["initial_words"]) == 12,
                "Euler packed conserved words")
        pinned = json.loads(BASELINE.read_bytes())
        if old is not None:
            require(old_rev == pinned["revision"] and digest(old) == pinned["executable_sha256"],
                    "incorrect historical replay binary")
            require(legacy_matrix(old, old_rev, work, False) == pinned["cases"], "historical outputs changed")
        actual = legacy_matrix(exe, rev, work, True)
        require(actual.keys() == pinned["cases"].keys(), "missing legacy cases")
        for name, obs in actual.items():
            require(obs == pinned["cases"][name], f"legacy fields or exported bytes changed for {name}")
    report = {"executable_sha256": digest(exe), "candidate_revision": rev,
              "legacy_executable_sha256": digest(old) if old else None, "legacy_revision": old_rev,
              "common_fe_final_weighted_l1_error": str(Q(27, 2**61))}
    if comparison:
        report["fp2_common_fe"] = comparison
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--baseline-revision")
    parser.add_argument("--fp2", action="store_true", help="compare the offline FP2 bound on the FE fixture")
    args = parser.parse_args()
    if bool(args.baseline) != bool(args.baseline_revision):
        parser.error("supply both --baseline and --baseline-revision")
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    print(json.dumps(replay(args.executable.resolve(), revision,
                            args.baseline.resolve() if args.baseline else None, args.baseline_revision, args.fp2), sort_keys=True))
