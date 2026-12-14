"""Compare native output with the frozen KERNEL-UNIFY U1 baseline."""

import argparse
import hashlib
from itertools import product
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile

from replay_fv2d_continuity import files
from test_fv1d import case_data, scheme, write_case
from test_fv2d_burgers import center_field
from test_run_output import INTEGRATORS, MESHES, RECONSTRUCTIONS

ROOT = Path(__file__).resolve().parents[1]
BASELINE = "ab7976a057b94e028db196fe02139593192d35e3"
CERTIFICATES = (
    "certification", "trajectory_certification", "interval_trajectory_certification",
    "euler_interval_trajectory_certification",
)


def controls():
    for i, (model, method, integrator, mesh) in enumerate(
        product(("burgers", "euler"), RECONSTRUCTIONS, INTEGRATORS, MESHES)
    ):
        end = .033 if model == "burgers" else .013
        yield f"matrix-{i:02}", case_data(model, 8, RECONSTRUCTIONS[method], MESHES[mesh],
            integrator=INTEGRATORS[integrator], policy="fixed", final_time=end, cfl=.2), 0
    for model in ("burgers", "euler"):
        yield f"explicit-equal-{model}", case_data(model, 8, RECONSTRUCTIONS["MUSCL minmod"], [.125] * 8,
            integrator="ssprk3", policy="fixed", final_time=.03, cfl=.2), 0
    for n in (1, 2, 3, 4):
        yield f"weno-short-{n}", case_data("burgers", n, RECONSTRUCTIONS["WENO-JS5"],
            integrator="ssprk3", policy="fixed", final_time=.03, cfl=.2), 0
    unlimited = scheme("muscl", "none")
    yield "later-stage-stop", case_data("burgers", 8, unlimited, steps=6, cfl=.8, cfl_max=.8), 2
    yield "adaptive-stage-stop", case_data("burgers", 8, unlimited,
        policy="adaptive", final_time=.2, cfl=.4, cfl_max=.4), 2
    yield "inadmissible-stage", case_data("euler", 8, integrator="ssprk2", policy="fixed",
        steps=1, cfl=100, cfl_max=100), 2
    yield "inadmissible-final", case_data("euler", 8, integrator="fe", policy="fixed",
        steps=1, cfl=100, cfl_max=100), 2
    missing_cfl = case_data("burgers", 8, integrator="fe", steps=1)
    missing_cfl["time"].pop("cfl")
    yield "invalid-missing-cfl", missing_cfl, 1
    bad_field = case_data("burgers", 8, integrator="fe", cfl=.2, steps=1)
    bad_field["initial_condition"]["u"] = "x + z"
    yield "invalid-field", bad_field, 1


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def command_path(binary, output, arguments, snapshot_every=1):
    snapshot = [] if snapshot_every is None else ["--snapshot-every", str(snapshot_every)]
    return [str(binary), *map(str, arguments), "--dump", *snapshot, "--output", str(output)]


def certification_bytes(output, digest, label):
    manifest_path = "run.json"
    if manifest_path not in output:
        raise ValueError(f"{label}: certificate run lacks its manifest")
    raw = output[manifest_path]
    document = json.loads(raw)
    identity_fields = [document[key]["executable_sha256"] for key in CERTIFICATES
                       if "executable_sha256" in document.get(key, {})]
    if not identity_fields or any(value != digest for value in identity_fields):
        raise ValueError(f"{label}: certificate manifest lacks its actual executable digest")
    identity = rb'("executable_sha256"\s*:\s*")' + digest.encode() + rb'(")'
    normalized, edits = re.subn(identity, rb"\g<1><verified build digest>\g<2>", raw)
    if edits != len(identity_fields):
        raise ValueError(f"{label}: unexpected executable identity fields in the manifest")
    return output | {manifest_path: normalized}


def replay_pair(binaries, digests, arguments, label, directory, env,
                exit_status=0, certified=False, *, cfl_stop=None, snapshot_every=1, timeout=180):
    output = directory / "output"
    outcomes = []
    commands = []
    for binary, digest in zip(binaries, digests, strict=True):
        command = command_path(binary, output, arguments, snapshot_every)
        commands.append(command)
        run = subprocess.run(command, env=env, cwd=ROOT, capture_output=True, timeout=timeout)
        if run.returncode != exit_status:
            raise ValueError(f"{label}: {binary} returned {run.returncode}, expected {exit_status}: {run.stderr!r}")
        saved = files(output)
        if certified:
            saved = certification_bytes(saved, digest, label)
        outcomes.append((run.stdout, run.stderr, saved))
        if output.exists():
            shutil.rmtree(output)
    (stdout, stderr, expected), (next_stdout, next_stderr, actual) = outcomes
    if (stdout, stderr) != (next_stdout, next_stderr):
        raise ValueError(f"{label}: console bytes differ\nlegacy: {(stdout, stderr)!r}\ncandidate: {(next_stdout, next_stderr)!r}")
    if expected != actual:
        changed = sorted(name for name in expected.keys() | actual.keys() if expected.get(name) != actual.get(name))
        raise ValueError(f"{label}: saved bytes differ in {changed}")
    report = {"case": label, "commands": commands, "exit": exit_status, "files": len(actual),
              "checked_executable_identity": certified}
    if cfl_stop is not None:
        match = re.search(rb"step (\d+) stage (\d+) cell (\d+): CFL stop", stderr)
        if match is None:
            raise ValueError(f"{label}: expected a CFL stop diagnostic")
        step, stage, slot = map(int, match.groups())
        if (step, stage) != cfl_stop:
            raise ValueError(f"{label}: CFL stop at step {step}, stage {stage}, expected {cfl_stop}")
        report["cfl_stop"] = {"step": step, "stage": stage, "cell": slot}
        report["stderr_sha256"] = hashlib.sha256(stderr).hexdigest()
    print(json.dumps(report), flush=True)

    return actual


def replay(legacy_dir, candidate_dir, candidate_revision):
    env = os.environ | {"CFDLEAN_REVISION": BASELINE}
    paths = [Path(p) for p in git("ls-tree", "-r", "--name-only", BASELINE, "--", "cases").decode().splitlines()]
    labels = {"fv1d": ("burgers-", "euler-"), "fv2d": ("advection2d-", "burgers2d-", "fixed-")}
    print(json.dumps({"baseline": BASELINE, "candidate": candidate_revision, "cwd": str(ROOT),
                      "runner": env.get("RUNNER_OS"), "architecture": env.get("RUNNER_ARCH")}))
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        for executable, prefixes in labels.items():
            binaries = (legacy_dir / executable, candidate_dir / executable)
            digests = tuple(hashlib.sha256(binary.read_bytes()).hexdigest() for binary in binaries)
            print(json.dumps({"executable": executable, "baseline_sha256": digests[0], "candidate_sha256": digests[1]}))
            for path in paths:
                if path.suffix != ".json" or not path.name.startswith(prefixes):
                    continue
                case = work / path.name
                case.write_bytes(git("show", f"{BASELINE}:{path}"))
                arguments = ["--case", case]
                # Keep the 2D shock replay on the same grid size as the periodic sine controls.
                if path.name == "burgers2d-shock-sheared-bj.json":
                    arguments.extend(("--cells", "16"))
                replay_pair(binaries, digests, arguments, path.name, work, env)
            if executable == "fv1d":
                for name, inputs, status in controls():
                    case = work / f"{name}.json"
                    write_case(case, inputs)
                    replay_pair(binaries, digests, ["--case", case], name, work, env, status)
                for file, flags in (
                    ("burgers-sine-e1.json", ("--e1-budget", "1/1000000000000")),
                    ("burgers-sine-e1s.json", ("--e1s-budget", "1/1000000000000")),
                    ("burgers-sine-minmod-smoke.json", ("--e1i-budget", f"1/{2**44}", "--e1i-width", f"1/{2**56}")),
                    ("euler-density-wave.json", ("--e1e-budget", f"1/{2**38}", "--e1e-width", f"1/{2**48}")),
                ):
                    replay_pair(binaries, digests, ["--case", work / file, *flags], f"certificate-{file}",
                                work, env, certified=True)
                continue
            stop = json.loads((work / "burgers2d-sine-sheared-muscl.json").read_bytes())
            stop["mesh"]["cells"] = 3
            stop["initial_condition"] = {"sampling": {"kind": "center"},
                                         "u": center_field([[1, -3, -4], [-4, -1, -2], [-3, 3, -1]])}
            stop["time"] = {"integrator": "ssprk3", "cfl": 1, "cfl_max": 1, "steps": 1}
            case = work / "burgers2d-stage-stop.json"
            write_case(case, stop)
            replay_pair(binaries, digests, ["--case", case], case.stem, work, env, 2)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("legacy_dir", type=Path)
    parser.add_argument("candidate_dir", type=Path)
    parser.add_argument("candidate_revision")
    args = parser.parse_args()
    replay(args.legacy_dir.resolve(), args.candidate_dir.resolve(), args.candidate_revision)
