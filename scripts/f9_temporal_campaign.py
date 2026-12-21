"""Replay the frozen 8×8 compact comparison on one installed fv2d."""

import argparse
import json
from time import monotonic
import resource
from pathlib import Path

from check_f9_installed import canonical, decoded, digest_path
from check_f9_affine_open import full_receipt
from check_f9_reconstruction_blend import check_trace
from f9_smooth_contact import analytic_density, first_visit, make_case
from f9_spatial_campaign import run_visit, scope_command
from f9_temporal_contact import COMPACT, compact_scale, read_run, weighted_l1


def replay(binary, case, run, scope, limit=3600):
    for action in ("capture", "replay"):
        result, cost = run_visit(binary, case, run, action, scope, limit)
        if cost is None:
            raise RuntimeError(f"{case} {action}: {result}")
    (run / "replay-status.json").write_bytes(canonical(result))


def new_scale(case, trace, stage, run):
    check_trace(case, trace)
    volume = [decoded(w) for w in run["mesh"]["volumes"]]
    flux = [0.0] * len(volume)
    for face in stage["interior"]:
        value = decoded(face["transfer_words"][0])
        flux[face["owner"]["cell"]] += value
        flux[face["neighbor"]] -= value
    for face in stage["boundary"]:
        flux[face["owner"]["cell"]] += decoded(face["transfer_words"][0])
    residual = [-q/v for q, v in zip(flux, volume, strict=True)]
    exact = [analytic_density(2, 8, i, 0)[1] for i in range(len(volume))]
    return weighted_l1(residual, exact, volume) / 8


def compare(install, target, method, correction, user_scope):
    scope = scope_command(user_scope)
    binary = install / "bin/fv2d"
    binary_digest = digest_path(binary)
    target.mkdir()
    scale_dir = target / f"{correction}-{method}-scale"
    config = make_case(2, 8, method, correction, 1/256)
    case = target / "scale-input.json"
    case.write_bytes(canonical(config))
    replay(binary, case, scale_dir, scope_command(user_scope, 4096), 600)
    (scale_dir / "case.json").write_bytes(case.read_bytes())
    scale_trace = scale_dir / "f9-trace.json"
    run, stage = first_visit(case, scale_trace)
    if run["executable_sha256"] != binary_digest:
        raise ValueError("the FE witness uses a different binary")
    if correction == "blend-reconstruction":
        scale = new_scale(config, json.loads(scale_trace.read_bytes()), stage, run)
    else:
        scale = compact_scale(target, correction, method, run)
    volume = [decoded(w) for w in run["mesh"]["volumes"]]
    pin = {"scale": scale, "case_sha256": digest_path(case), "trace_sha256": digest_path(scale_trace),
           "executable_sha256": binary_digest, "mesh_sha256": run["mesh_sha256"]}
    (target / "verified-scale.json").write_bytes(canonical(pin))
    previous, comparisons = None, []
    for denominator in (256, 512, 1024):
        config = make_case(2, 8, method, correction, 1/denominator)
        config["time"].update(steps=denominator//8, integrator="ssprk3")
        config["evidence"]["kind"] = COMPACT
        path = target / f"dt-{denominator}.json"
        path.write_bytes(canonical(config))
        output = path.with_suffix("")
        if correction == "blend-reconstruction":
            captured,capture_cost = run_visit(binary,path,output,"capture",scope)
            if capture_cost is None:
                raise RuntimeError(f"{path} capture: {captured}")
            replay_cost = None

            def expand(directory):
                nonlocal replay_cost
                verdict,replay_cost = run_visit(binary,path,output,"batch",scope,batch_output=directory)
                if replay_cost is None:
                    raise RuntimeError(f"{path} batch replay: {verdict}")
                (output/"replay-status.json").write_bytes(canonical(verdict))
                return verdict

            started = monotonic()
            _,full = full_receipt(binary,target,path,output,batch=expand)
            received = monotonic()
            checked = check_trace(config,full)
            fe_visits = sum(row["kind"]=="forward" for s in full["run"]["steps"] for row in s["stages"])
            assert checked==denominator//8 and fe_visits==3*checked
            (output/"weak-oracle.json").write_bytes(canonical({
                "seconds":monotonic()-received,
                "reception_seconds":max(0,received-started-replay_cost["wall_seconds"]),
                "reader_peak_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                "capture_cost":capture_cost,"batch_cost":replay_cost, "checked_fe_visits":fe_visits,
                "report_bytes":(output/"f9-trace.json").stat().st_size,
                "batch_bytes":(target/(path.stem+"-batch")/"f9-expanded-batch.json").stat().st_size,
            }))
        else:
            replay(binary, path, output, scope)
        trajectory, dt = read_run(path, output / "f9-trace.json", COMPACT)
        if (trajectory["executable_sha256"], trajectory["mesh_sha256"], trajectory["initial_words"]) != (
                binary_digest, run["mesh_sha256"], run["initial_words"]):
            raise ValueError("the compact comparison differs from its FE witness")
        if dt != 1/denominator:
            raise ValueError("wrong compact step")
        density = [decoded(row[0]) for row in trajectory["final_words"]]
        if previous is not None:
            difference = weighted_l1(previous, density, volume)
            comparisons.append({"dt": dt, "difference": difference, "passed": difference < scale/10})
            (target / "time-result.json").write_bytes(canonical({"scale": pin, "pairs": comparisons}))
            if comparisons[-1]["passed"]:
                return
        previous = density
    raise ValueError("common-time error exceeds a tenth of the verified FE scale")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--install", type=Path, required=True)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--method", choices=("muscl", "weno-js5"), required=True)
    parser.add_argument("--correction", choices=("epo", "blend", "blend-reconstruction"), required=True)
    parser.add_argument("--user-scope", action="store_true", help="use a user systemd instance for local replay")
    args = parser.parse_args()
    compare(args.install.resolve(), args.evidence.resolve(), args.method, args.correction, args.user_scope)
