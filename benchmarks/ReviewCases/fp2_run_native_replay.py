#!/usr/bin/env python3
"""Replay the FP2-RUN activation against an independent rational oracle on Linux x86-64."""

import argparse
from fractions import Fraction as Q
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from contracts_manifest_replay import B, S, INTERVAL, SHADOW, check_common_evidence, digest, fixture, require
from fp2_fe_oracle import forward_majorant
from u5_shadow_burgers_oracle import GRID, INITIAL, observations


def word(value):
    return str(int.from_bytes(struct.pack(">d", value), "big"))


def replay(executable, revision, toolchain, work):
    binary = digest(executable)
    amplitude, width, timestep = Q(17, 16), Q(1, 4), Q(1, 32)
    _, defect, peak = forward_majorant(amplitude, width, timestep)
    prior = {
        "amplitude_word": word(amplitude),
        "timestep_cap_word": word(timestep),
        "max_steps": "4",
        "error_budget": str(4 * defect),
    }
    installed = work / "test-qualification"
    installed.mkdir()
    qualification = {
        "schema_version": 1,
        "executable_sha256": binary,
        "scientific_revision": revision,
        "target": "linux-x86_64-sse2-le",
        "lean_toolchain": "leanprover/lean4:v4.36.0",
        "compiler_sha256": digest(toolchain / "bin/clang"),
        "runtime_sha256": digest(toolchain / "lib/lean/libleanrt.a"),
        "compiler_flags": ["-ffp-contract=off", "-fno-fast-math"],
    }
    record = installed / (binary + ".json")
    record.write_text(json.dumps(qualification, sort_keys=True) + "\n")

    checks = []

    def invoke(case, methods, *, qualified=True, raw=None, file_error=None, flags=()):
        case_dir = work / str(len(checks))
        case_dir.mkdir()
        (case_dir / "case.json").write_text(json.dumps(case) + "\n")
        request = (json.dumps({"schema_version": 1, "methods": methods}) + "\n").encode() if raw is None else raw
        (case_dir / "request.json").write_bytes(request)
        cmd = [
            "bwrap", "--ro-bind", "/", "/", "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/usr/share",
            "--dir", "/usr/share/cfdlean", "--bind", str(case_dir), str(case_dir),
        ]
        if qualified:
            cmd.extend(["--ro-bind", str(installed), "/usr/share/cfdlean/fp2-qualified"])
        cmd.extend([str(executable), "--case", "case.json", "--output", "output", "--guarantees", "request.json", *flags])
        result = subprocess.run(cmd, cwd=case_dir, capture_output=True, timeout=90,
                                env={**os.environ, "CFDLEAN_REVISION": revision})
        if file_error is not None:
            require(result.returncode == 1 and file_error in result.stderr, result.stderr.decode())
            return
        require(result.returncode == 0, result.stderr.decode())
        manifest = json.loads((case_dir / "output/run.json").read_bytes())["guarantees"]
        require(manifest["request_sha256"] == hashlib.sha256(request).hexdigest(), "unmodified request digest")
        return manifest

    def verdict(name, manifest, status, reason=None, prefix=None):
        row = manifest["results"]["a-priori"]
        require(row["status"] == status, f"{name}: {row}")
        if reason is not None:
            require(row["reason"] == reason, f"{name}: {row}")
        if prefix is not None:
            require(row["first_rejection"] == prefix and not row["prefixes"], f"{name}: {row}")
        checks.append(name)
        return row

    case = fixture()
    verdict("missing qualification", invoke(case, {"a-priori": prior}, qualified=False),
            "unavailable", "native-qualification-unavailable")
    verdict("unsupported scheme", invoke(fixture("ssprk2"), {"a-priori": False}), "unavailable", "path-unavailable")
    for external in (False, True):
        shadow = dict(SHADOW)
        if external:
            centers = observations("fe", external)["centers"]
            shadow.update(producer="external", initial_center=[str(int(value * GRID)) for value in INITIAL],
                          centers=[list(map(str, frame)) for frame in centers])
        manifest = invoke(case, {"a-priori": prior, B: INTERVAL, S: shadow},
                          flags=("--e1i-budget", "1/262144", "--e1i-width", "1/262144"))
        row = verdict(f"common fixture with external={external}", manifest, "accepted")
        rationals = {"B₀": Q(1), "B": amplitude, "d": width, "T": timestep, "D": defect,
                     "peak": peak, "budget": 4 * defect}
        require(all(row[key] == str(value) for key, value in rationals.items()), "a priori fields")
        require([row[key] for key in ("N", "K", "norm", "native_qualification")] ==
                [4, 4, "weighted-l1", digest(record)], "qualification and scope fields")
        require(row["prefixes"] == [
            {"prefix": k, "weighted_l1_upper_bound": str(k * defect)} for k in range(5)
        ], "exact a priori prefix bounds")
        tiny_peak = forward_majorant(Q(1), Q(16, 2**1074), Q(1, 2**1074))[2]
        checked = check_common_evidence(manifest, "fe", external, (Q(row["D"]), Q(row["peak"]), tiny_peak))
        require([value["a_priori"] for value in checked] ==
                [value["weighted_l1_upper_bound"] for value in row["prefixes"]], "same certified prefixes")

    def adjusted(name, fields, reason, prefix, selected_case=case):
        verdict(name, invoke(selected_case, {"a-priori": prior | fields}), "rejected", reason, prefix)

    adjusted("fourth prefix over budget", {"error_budget": str(Q(7, 2) * defect)}, "error-budget", 4)
    adjusted("cap one word below the first timestep",
             {"timestep_cap_word": str(int(word(timestep)) - 1)}, "timestep-cap", 1)
    adjusted("fixed plan above cap", {"max_steps": "3"}, "resource-limit", 0)
    long_cap = invoke(case, {"a-priori": prior | {"max_steps": "300"}, B: INTERVAL})
    verdict("shared trace with a priori cap above dyadic capacity", long_cap, "accepted")
    require(long_cap["results"][B]["status"] == "accepted", "dyadic capacity unchanged")
    many_cells = fixture(steps=1)
    many_cells["mesh"]["cells"] = 4097
    adjusted("cell capacity before a zero step limit", {"max_steps": "0"}, "resource-limit", 0, many_cells)
    explicit = fixture()
    explicit["mesh"]["grading"] = {"kind": "widths", "values": [0.25] * 4}
    verdict("explicit equal widths", invoke(explicit, {"a-priori": prior}), "unavailable", "path-unavailable")
    adaptive = fixture()
    adaptive["time"].pop("steps")
    adaptive["time"].update(policy="adaptive", final_time=0.125)
    adjusted("first adaptive excess", {"max_steps": "1", "timestep_cap_word": word(0.04)}, "step-excess", 2, adaptive)
    adjusted("empty run", {}, "empty-run", 0, fixture(steps=0))
    shorter = verdict("recheck a strict prefix", invoke(fixture(steps=3), {
        "a-priori": prior | {"error_budget": str(3 * defect)}
    }), "accepted")
    require(shorter["prefixes"][-1] == {"prefix": 3, "weighted_l1_upper_bound": str(3 * defect)},
            "independent strict-prefix certificate")
    verdict("nonobject with a large exponent",
            invoke(case, None, raw=b'{"schema_version":1,"methods":{"a-priori":[{"x":1e999999999}]}}'),
            "rejected", "invalid-parameters", 0)
    adjusted("forbidden sign", {"error_budget": "-0"}, "invalid-parameters", 0)
    adjusted("word decimal limit", {"amplitude_word": "0" * 21}, "resource-limit", 0)
    verdict("availability before malformed parameter",
            invoke(case, {"a-priori": {"bad": False}}, qualified=False),
            "unavailable", "native-qualification-unavailable")
    invoke(case, None, raw=b'{"schema_version":1,"methods":{"a-priori":[01]}}', file_error=b"expected")
    checks.append("malformed numeric token")
    invoke(case, None, raw=b'{"schema_version":1,"methods":{"a-priori":{},"a-prior\\u0069":{}}}',
           file_error=b"duplicate")
    checks.append("duplicate escaped reserved name")
    deep = b'{"schema_version":1,"methods":{"a-priori":' + b"[" * 10**6 + b"0" + b"]" * 10**6 + b"}}"
    verdict("million-level reserved array", invoke(case, None, raw=deep), "rejected", "invalid-parameters", 0)
    record.write_text(json.dumps(qualification | {
        "compiler_flags": qualification["compiler_flags"] + ["-ffp-contract=fast"]
    }) + "\n")
    verdict("disallowed flag in qualification", invoke(case, {"a-priori": prior}),
            "unavailable", "native-qualification-unavailable")
    record.write_text(json.dumps(qualification | {"executable_sha256": "0" * 64}) + "\n")
    verdict("mismatched qualification", invoke(case, {"a-priori": prior}),
            "unavailable", "native-qualification-unavailable")
    return {"executable_sha256": binary, "build_revision": revision, "checks": checks}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("revision")
    parser.add_argument("toolchain", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="cfdlean-fp2-run-") as work:
        print(json.dumps(replay(args.executable.resolve(), args.revision, args.toolchain.resolve(), Path(work))))


if __name__ == "__main__":
    main()
