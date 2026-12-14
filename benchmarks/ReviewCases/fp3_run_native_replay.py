"""Qualify SSPRK3 run manifests against the common Burgers fixture and separate native records."""

import argparse
from fractions import Fraction as Q
import hashlib
import json
import os
import re
from pathlib import Path
import struct
import subprocess
import tempfile

from contracts_manifest_replay import B, INTERVAL, S, SHADOW, digest, fixture, require
from e1im_case_fixtures import burgers
from fp3_ssprk3_oracle import COEFF_WORDS, check_observations, stage_majorants
from u5_shadow_burgers_oracle import DT, DX, GRID, INITIAL, STEPS, observations

CHECKER = "CFDLeanFP.BurgersFE.ssprk3_manifest_sound"


def word(number):
    return str(int.from_bytes(struct.pack(">d", number), "big"))


def replay(executable, revision, scientific_revision, toolchain, work):
    executable_hash = digest(executable)
    common = {
        "schema_version": 1,
        "executable_sha256": executable_hash,
        "scientific_revision": scientific_revision,
        "target": "linux-x86_64-sse2-le",
        "lean_toolchain": "leanprover/lean4:v4.36.0",
        "compiler_sha256": digest(toolchain / "bin/clang"),
        "runtime_sha256": digest(toolchain / "lib/lean/libleanrt.a"),
        "compiler_flags": ["-ffp-contract=off", "-fno-fast-math"],
    }
    fp3_record = common | {"method": "ssprk3", "checker_theorem": CHECKER}
    fe_dir, ssprk3_dir = (work / name for name in ("fp2-qualified", "fp3-qualified"))
    for directory in (fe_dir, ssprk3_dir):
        directory.mkdir()

    file_name = executable_hash + ".json"

    def record(directory, payload):
        path = directory / file_name
        path.write_text(json.dumps(payload, sort_keys=True) + "\n")
        return digest(path)

    record(fe_dir, common)
    qualification = record(ssprk3_dir, fp3_record)
    envelope = Q(17, 16)
    width = DX
    cap = DT
    local = stage_majorants(envelope, width, cap)["local_allowance"]
    per_step = len(INITIAL) * width * local
    request = {
        "amplitude_word": word(envelope),
        "timestep_cap_word": word(cap),
        "max_steps": str(STEPS),
        "error_budget": str(STEPS * per_step),
    }
    cases = []
    outcomes = {}
    common_reports = {}

    def invoke(case, methods, installed=(), stage_stop=None, sample_environment=False):
        case_dir = Path(tempfile.mkdtemp(prefix="case-", dir=work))
        (case_dir / "case.json").write_text(json.dumps(case) + "\n")
        source = (json.dumps({"schema_version": 1, "methods": methods}) + "\n").encode()
        (case_dir / "request.json").write_bytes(source)
        cmd = ["bwrap", "--ro-bind", "/", "/", "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/usr/share",
               "--dir", "/usr/share/cfdlean", "--bind", str(case_dir), str(case_dir)]
        for directory in installed:
            cmd.extend(["--ro-bind", str(directory), "/usr/share/cfdlean/" + directory.name])
        if sample_environment:
            debugger = case_dir / "environment.gdb"
            debugger.write_text("""set disable-randomization off
set startup-with-shell off
set debuginfod enabled off
break cfdlean_fp2_environment_ok
commands
  silent
  printf "CFDLEAN_FP3_ENV %u %u\\n", $mxcsr, $fctrl
  continue
end
run
""")
            cmd.extend(["--ro-bind", "/usr/share/gdb", "/usr/share/gdb", "gdb", "-nx", "-batch",
                        "--return-child-result", "-x", str(debugger), "--args"])
        cmd.extend([str(executable), "--case", "case.json", "--output", "output", "--guarantees", "request.json",
                    "--e1i-budget", "1/262144", "--e1i-width", "1/262144"])
        finished = subprocess.run(cmd, cwd=case_dir, capture_output=True, timeout=90,
                                  env={**os.environ, "CFDLEAN_REVISION": revision})
        if stage_stop is not None:
            require(finished.returncode == 2 and stage_stop in finished.stderr
                    and not (case_dir / "output" / "run.json").exists(), finished.stderr.decode())
            return None
        require(finished.returncode == 0, finished.stderr.decode())
        output = json.loads((case_dir / "output" / "run.json").read_bytes())["guarantees"]
        require(output["request_sha256"] == hashlib.sha256(source).hexdigest(), "request SHA-256")
        require(output["claimed_build_revision"] == revision and output["executable_sha256"] == executable_hash,
                "claim belongs to a different executable")
        if sample_environment:
            samples = re.findall(rb"^CFDLEAN_FP3_ENV ([0-9]+) ([0-9]+)$", finished.stdout, re.M)
            phases = ["creation", *(f"observation-{step}" for step in range(1, STEPS + 1)), "finish"]
            require(len(samples) == len(phases), "expected a native environment guard at creation, observations and finish")
            output["environment_samples"] = []
            for phase, (sse, x87) in zip(phases, samples, strict=True):
                mxcsr, control = int(sse), int(x87)
                require(mxcsr & 0xE040 == 0 and control & 0x0C00 == 0, f"incompatible rounding at {phase}")
                output["environment_samples"].append(dict(phase=phase, mxcsr=hex(mxcsr), x87_control=hex(control)))
        return output

    def verdict(name, report, status, reason=None, prefix=None):
        row = report["results"]["a-priori"]
        require(row["status"] == status, f"{name}: {row}")
        if reason is not None:
            require(row["reason"] == reason, f"{name}: {row}")
        if prefix is not None:
            require(row["first_rejection"] == prefix and row["prefixes"] == [], f"{name}: {row}")
        cases.append(name)
        outcomes[name] = row
        return row

    case = fixture("ssprk3")
    only_prior = {"a-priori": request}
    verdict("missing SSPRK3 qualification", invoke(case, only_prior), "unavailable", "native-qualification-unavailable")
    verdict("FE record cannot authorize SSPRK3", invoke(case, only_prior, (fe_dir,)),
            "unavailable", "native-qualification-unavailable")
    verdict("SSPRK3 record cannot authorize FE", invoke(fixture("fe"), only_prior, (ssprk3_dir,)),
            "unavailable", "native-qualification-unavailable")
    verdict("SSPRK2 path unavailable", invoke(fixture("ssprk2"), only_prior, (ssprk3_dir,)),
            "unavailable", "path-unavailable")

    for label, alteration in (
        ("wrong integrator", {"method": "fe"}),
        ("wrong theorem", {"checker_theorem": "CFDLeanFP.BurgersFE.manifest_sound"}),
        ("wrong scientific revision", {"scientific_revision": "0" * 40}),
        ("other executable", {"executable_sha256": "0" * 64}),
    ):
        record(ssprk3_dir, fp3_record | alteration)
        verdict(label, invoke(case, only_prior, (ssprk3_dir,)), "unavailable", "native-qualification-unavailable")
    (ssprk3_dir / file_name).write_text("{ invalid record\n")
    verdict("malformed SSPRK3 record", invoke(case, only_prior, (ssprk3_dir,)),
            "unavailable", "native-qualification-unavailable")
    require(record(ssprk3_dir, fp3_record) == qualification, "SSPRK3 qualification metadata changed")

    for external in (False, True):
        shadow = dict(SHADOW)
        if external:
            centers = observations("ssprk3", True)["centers"]
            shadow.update(producer="external", initial_center=[str(int(value * GRID)) for value in INITIAL],
                          centers=[list(map(str, frame)) for frame in centers])
        report = invoke(case, {"a-priori": request, B: INTERVAL, S: shadow}, (ssprk3_dir,))
        accepted = verdict(f"common fixture with external={external}", report, "accepted")
        require(accepted["native_qualification"] == qualification, "SSPRK3 record digest")
        actual_coefficients = tuple(f"{int(value):016x}" for value in report["replay"]["blend_coefficient_words"])
        require(actual_coefficients == COEFF_WORDS, "compiled coefficient words")
        checked = check_observations(report, issued=True, external=external)
        common_reports["external" if external else "internal"] = {
            "request_sha256": report["request_sha256"], "replay": report["replay"],
            "results": report["results"], "oracle": checked,
        }

    observed_environment = invoke(case, only_prior, (ssprk3_dir,), sample_environment=True)
    observed_row = observed_environment["results"]["a-priori"]
    require(observed_row == common_reports["internal"]["results"]["a-priori"],
            "observing guard samples changed the certified result")

    changed = fixture("ssprk3")
    initial_expression = changed["initial_condition"]["u"]
    require("then -1 else" in initial_expression, "unexpected initial fixture")
    changed["initial_condition"]["u"] = initial_expression.replace("then -1 else", "then -1.125 else", 1)
    verdict("changed initial word outside the envelope", invoke(changed, only_prior, (ssprk3_dir,)),
            "rejected", "envelope", 0)

    for label, fields, reason, first in (
        ("FE peak over the binary64 limit", {"amplitude_word": word(2.0**600)}, "overflow", 0),
        ("requested timestep cap violates CFL", {"timestep_cap_word": word(1/8)}, "cfl", 0),
        ("envelope has no retention margin", {"amplitude_word": word(1)}, "retention", 0),
        ("last prefix over budget", {"error_budget": str((STEPS - 1) * per_step)}, "error-budget", STEPS),
        ("cap below first saved timestep", {"timestep_cap_word": str(int(word(cap)) - 1)}, "timestep-cap", 1),
        ("fixed plan above cap", {"max_steps": str(STEPS - 1)}, "resource-limit", 0),
    ):
        report = invoke(case, {"a-priori": request | fields}, (ssprk3_dir,))
        verdict(label, report, "rejected", reason, first)
    prefix = fixture("ssprk3", steps=STEPS - 1)
    report = invoke(prefix, {"a-priori": request | {"error_budget": str((STEPS - 1) * per_step)}}, (ssprk3_dir,))
    row = verdict("independently revalidated strict prefix", report, "accepted")
    require(row["prefixes"][-1] == {
        "prefix": STEPS - 1, "weighted_l1_upper_bound": str((STEPS - 1) * per_step),
    }, "strict prefix differs from its original bound")

    stop = burgers(integrator="ssprk3", cells=4, steps=1, cfl=1.125, reconstruction="first-order",
                    u="if x < 0.25 then 1 else if x < 0.5 then -1 else if x < 0.75 then 1 else -1")
    stop["time"]["cfl_max"] = 1.2
    invoke(stop, only_prior, (ssprk3_dir,), stage_stop=b"step 1 stage 2 cell 0: CFL stop")
    cfl_case = "later stage CFL rejection issues no manifest"
    cases.append(cfl_case)
    outcomes[cfl_case] = {"exit_status": 2, "manifest_written": False}

    return {"executable_sha256": executable_hash, "scientific_revision": scientific_revision,
            "qualification_sha256": qualification, "compiled_coefficient_words": list(COEFF_WORDS),
            "fixture_qualification": fp3_record, "controls": cases, "outcomes": outcomes,
            "common_ssprk3": common_reports, "environment_samples": observed_environment["environment_samples"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("revision")
    parser.add_argument("scientific_revision")
    parser.add_argument("toolchain", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="cfdlean-fp3-native-") as directory:
        print(json.dumps(replay(args.executable.resolve(), args.revision, args.scientific_revision,
                                args.toolchain.resolve(), Path(directory)), sort_keys=True))
