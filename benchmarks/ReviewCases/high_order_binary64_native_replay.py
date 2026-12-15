"""Exercise the normal fv1d case-file interface in a fixture-only mount namespace."""

import argparse
import copy
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import os
import subprocess
import tempfile
import time

from high_order_binary64_oracle import MUSCL, WENO, check_rational_fixture, check_replay, require

KEY = "burgers-high-order-weighted-l1"
REQUEST = {"precision": 96, "width_budget": "1/274877906944", "weighted_l1_budget": "1/274877906944", "max_steps": 128}
SMOOTH = "1 + sin(2*pi*(x+1/64))/8 + cos(4*pi*x)/64"
EXTREMA = "if x < 3/8 then 1/2+x/8 else 1+x/8"
RATIONAL = ["1", "9/8", "5/4", "11/8", "3/2", "19/16", "17/16", "7/8"]
EPSILON = 1 / 32768


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def case(method, cells=8, expression=SMOOTH, *, target=1/64, cfl=1/32, cap=1/2, steps=None):
    scheme = {"reconstruction": "muscl", "limiter": "vanleer"} if method == MUSCL else {
        "reconstruction": "weno-js5", "weno_epsilon": EPSILON}
    clock = {"integrator": "ssprk3", "policy": "fixed", "cfl": cfl, "cfl_max": cap}
    clock.update({"final_time": target} if steps is None else {"steps": steps})
    return {"schema_version": 1, "model": {"name": "burgers"}, "scheme": scheme, "time": clock,
            "mesh": {"cells": cells, "grading": {"kind": "uniform"}},
            "initial_condition": {"sampling": {"kind": "center"}, "u": expression}}


def piecewise(values):
    expression = str(values[-1])
    for i, value in reversed(list(enumerate(values[:-1], 1))):
        expression = f"if x < {i}/{len(values)} then ({value}) else ({expression})"
    return expression


def replay(executable, revision, toolchain, pins, work, qualification_output=None):
    executable_hash = digest(executable)
    common = {"schema_version": 1, "executable_sha256": executable_hash, "target": "linux-x86_64-sse2-le",
              "lean_toolchain": "leanprover/lean4:v4.36.0", "compiler_sha256": digest(toolchain / "bin/clang"),
              "runtime_sha256": digest(toolchain / "lib/lean/libleanrt.a"),
              "compiler_flags": ["-ffp-contract=off", "-fno-fast-math"]}
    fixture = work / "ho-binary64-qualified"
    fixture.mkdir()
    hashes, qualification, observed, measurements = {}, {}, {}, {}
    for method, pin in pins.items():
        short = "muscl" if method == MUSCL else "weno"
        qualification[method] = common | {"method": method, "scientific_revision": pin,
                                         "checker_theorem": f"CFDLean.Exec.FV.Contracts.HighOrderBinary64.{short}_record_sound"}
        (fixture / method).mkdir()

    def write_fixture(method, record):
        path = fixture / method / (executable_hash + ".json")
        path.write_text(json.dumps(record, sort_keys=True) + "\n")
        return digest(path)

    def invoke(label, fixture_case, request=None, installed=True, failure=None, check=True):
        workspace = Path(tempfile.mkdtemp(prefix="sample-", dir=work))
        source = workspace / "case.json"
        source.write_text(json.dumps(fixture_case, sort_keys=True) + "\n")
        request_path = workspace / "request.json"
        if request is None:
            request = REQUEST | {"precision": 1024 if fixture_case["scheme"]["reconstruction"] == "weno-js5" else 96}
        request_path.write_text(json.dumps({"schema_version": 1, "methods": {KEY: request}}, sort_keys=True) + "\n")
        cmd = ["bwrap", "--die-with-parent", "--ro-bind", "/", "/", "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/usr/share",
               "--dir", "/usr/share/cfdlean", "--bind", str(workspace), str(workspace)]
        if installed:
            cmd += ["--ro-bind", str(fixture), "/usr/share/cfdlean/ho-binary64-qualified"]
        cmd += [str(executable), "--case", "case.json", "--output", "output", "--guarantees", "request.json"]
        peak_path = workspace / "peak-rss.txt"
        timed = ["/usr/bin/time", "--quiet", "--format", "%M", "--output", str(peak_path), *cmd]
        start = time.monotonic()
        process = subprocess.run(timed, cwd=workspace, capture_output=True, timeout=240,
                                 env={**os.environ, "CFDLEAN_REVISION": revision})
        elapsed = time.monotonic() - start
        stderr = process.stderr.decode()
        manifest_path = workspace / "output/run.json"
        if failure is not None:
            code, complaint = failure
            require(process.returncode == code and complaint in stderr and not manifest_path.exists(),
                    f"{label}: expected native stop {failure}, got {process.returncode} {stderr}")
            observed[label] = {"exit": code, "stderr": stderr}
            return None, None, None
        require(process.returncode == 0, f"{label}: fv1d failed: {stderr}")
        manifest = json.loads(manifest_path.read_bytes())
        guarantees = manifest["guarantees"]
        receipt = guarantees["results"][KEY]
        if check:
            require(receipt["case_sha256"] == digest(source) and receipt["request_sha256"] == digest(request_path),
                    f"{label}: case or request provenance")
            require(guarantees["executable_sha256"] == executable_hash, f"{label}: wrong binary")
        observed[label] = {"status": receipt["status"], "reason": receipt.get("reason"),
                           "prefix": receipt.get("failing_prefix"), "slot": receipt.get("failing_slot")}
        measurement = {"seconds": elapsed, "peak_rss_kib": int(peak_path.read_text().strip()),
                       "manifest_bytes": manifest_path.stat().st_size}
        return receipt, measurement, manifest

    def expect(label, row, status, reason=None, prefix=None, slot=None):
        require(row["status"] == status and row.get("reason") == reason,
                f"{label}: expected {status}/{reason}, got {observed[label]}")
        if prefix is not None:
            require(row.get("failing_prefix") == prefix and row.get("failing_slot") == slot,
                    f"{label}: wrong rejection location {observed[label]}")

    detailed, oracle_outcomes = {}, {}
    for method, payload in qualification.items():
        wanted = REQUEST | {"precision": 1024 if method == WENO else 96}
        label = f"{method}: missing qualification"
        missing, _, _ = invoke(label, case(method), installed=False)
        expect(label, missing, "unavailable", "native-qualification-unavailable")
        if len(qualification) > 1:
            other = WENO if method == MUSCL else MUSCL
            wrong_record = qualification[other]
        else:
            wrong_record = payload | {"method": WENO, "checker_theorem": "CFDLean.Exec.FV.Contracts.HighOrderBinary64.weno_record_sound"}
        for name, bad in (
            ("swapped method", wrong_record), ("wrong revision", payload | {"scientific_revision": "0" * 40}),
            ("wrong executable", payload | {"executable_sha256": "0" * 64}),
        ):
            write_fixture(method, bad)
            label = f"{method}: {name}"
            row, _, _ = invoke(label, case(method))
            expect(label, row, "unavailable", "native-qualification-unavailable")
        hashes[method] = write_fixture(method, payload)
        label = f"{method}: precision for the other variant"
        row, _, _ = invoke(label, case(method), wanted | {"precision": 96 if method == WENO else 1024})
        expect(label, row, "rejected", "invalid-parameters", 0, 0)
        label = f"{method}: 4097-bit weighted budget"
        row, _, _ = invoke(label, case(method), wanted | {"weighted_l1_budget": str(1 << 4096)})
        expect(label, row, "rejected", "resource-limit", 0, 0)
        if method == WENO:
            label = f"{method}: zero width budget"
            row, _, _ = invoke(label, case(method), wanted | {"width_budget": "0"})
            expect(label, row, "rejected", "width-budget", 1, 1)
        smooth8 = None
        for name, expression in (("smooth", SMOOTH), ("extrema", EXTREMA)):
            for cells in (8, 16, 32):
                label = f"{method}: {name}/{cells}"
                row, measurement, manifest = invoke(label, case(method, cells, expression))
                expect(label, row, "accepted")
                require(row["qualification_sha256"] == hashes[method] and row["method"] == method and
                        row["scientific_revision"] == pins[method] and row["executable_sha256"] == executable_hash
                        and row["precision"] == wanted["precision"],
                        label + ": installed provenance")
                require(len(row["trace"]) >= 4 and len(row["trace"]) == manifest["steps"] and
                        Q(str(manifest["final_time"])) == Q(1, 64) and
                        row["trace"][-1]["output_words"] != row["initial_words"], label + ": nontrivial final-time run")
                if cells == 8:
                    oracle_outcomes[label] = check_replay(row)
                    detailed[label] = row
                    if name == "smooth":
                        smooth8 = row
                stages = [stage for step in row["trace"] for stage in step["stages"]]
                measurements[label] = {**measurement, "steps": len(row["trace"]),
                    "max_width": str(max(Q(stage["maximum_width"]) for stage in stages)),
                    "max_weighted_bound": str(max(Q(stage["weighted_l1_upper_bound"]) for stage in stages))}
        label = f"{method}: exact rational stage enclosure"
        rationale, _, _ = invoke(label, case(method, expression=piecewise(RATIONAL), target=1/1024))
        expect(label, rationale, "accepted")
        check_rational_fixture(rationale)
        detailed[label] = rationale
        require(smooth8 is not None, "no smooth trajectory")
        cap = max(Q(stage["weighted_l1_upper_bound"]) for step in smooth8["trace"] for stage in step["stages"])
        require(cap > 0, "budget control has no positive bound")
        label = f"{method}: exact budget equality"
        row, _, _ = invoke(label, case(method), wanted | {"weighted_l1_budget": str(cap)})
        expect(label, row, "accepted")
        label = f"{method}: half weighted budget"
        row, _, _ = invoke(label, case(method), wanted | {"weighted_l1_budget": str(cap / 2)})
        expect(label, row, "rejected", "error-budget")
        corrupt = copy.deepcopy(smooth8)
        changed = corrupt["trace"][1]["stages"][3]["words"]
        changed[2] = str(int(changed[2]) + 1)
        try:
            check_replay(corrupt)
        except AssertionError as error:
            require(str(error) == "prefix 2, slot 4: word-binding", str(error))
            observed[f"{method}: corrupted FE3 replay"] = {"status": "rejected", "prefix": 2, "slot": 4,
                                                           "reason": "word-binding"}
        else:
            raise AssertionError("the independent replay accepted a one-word FE3 mutation")
    wrong_path = case(MUSCL)
    wrong_path["scheme"] = {"reconstruction": "first-order"}
    label = "wrong reconstruction"
    row, _, _ = invoke(label, wrong_path)
    expect(label, row, "unavailable", "path-unavailable")
    wrong_path["scheme"]["flux"] = "hll"
    label = "wrong HLL flux"
    row, _, _ = invoke(label, wrong_path, check=False)
    expect(label, row, "unavailable", "requires-rusanov-flux")
    require(isinstance(row["case_sha256"], str) and isinstance(row["request_sha256"], str), label + ": provenance")
    label = "driver overflow"
    invoke(label, case(MUSCL, expression="1e200", steps=1), failure=(2, "non-finite Burgers state"))
    label = "driver rejects FE2 CFL"
    invoke(label, case(MUSCL, expression=piecewise([1, -1] * 4), cfl=9/8, cap=6/5, steps=1), failure=(2, "stage 2"))
    label = "driver accepts but exact certificate cap rejects FE1"
    row, _, _ = invoke(label, case(MUSCL, expression="1 + sin(2*pi*(x+1/64))/128", cfl=3/4, cap=1, steps=1))
    expect(label, row, "rejected", "stage-cfl-cap", 1, 1)
    if WENO in pins:
        bad = case(WENO)
        bad["scheme"]["weno_epsilon"] = 0
        invoke("zero WENO regularization refused by case reader", bad, failure=(1, "epsilon"))
    if qualification_output is not None:
        qualification_output.mkdir(parents=True, exist_ok=True)
        for method in pins:
            name = executable_hash + ".json"
            source = fixture / method / name
            require(digest(source) == hashes[method], f"{method}: final qualification differs from replay")
            output = qualification_output / method
            output.mkdir()
            (output / name).write_bytes(source.read_bytes())
    return {"commit": revision, "tree": subprocess.check_output(["git", "rev-parse", "HEAD^{tree}"], text=True).strip(),
            "runner": os.getenv("ImageVersion", "local"), "executable_sha256": executable_hash,
            "scientific_revisions": pins, "qualification_sha256": hashes, "controls": observed,
            "measurements": measurements, "oracle_outcomes": oracle_outcomes, "replays": detailed}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("toolchain", type=Path)
    parser.add_argument("--muscl-pin", required=True)
    parser.add_argument("--weno-pin")
    parser.add_argument("--qualification-output", type=Path)
    options = parser.parse_args()
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    pins = {MUSCL: options.muscl_pin}
    if options.weno_pin:
        pins[WENO] = options.weno_pin
    with tempfile.TemporaryDirectory(prefix="cfdlean-ho64-fixtures-") as work:
        result = replay(options.executable.resolve(), revision, options.toolchain, pins, Path(work),
                        options.qualification_output)
        print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
