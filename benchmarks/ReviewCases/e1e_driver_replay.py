"""Check the compiled case-only Euler certificate against the frozen oracle."""

import argparse
from copy import deepcopy
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

from e1e_euler_oracle import (
    ERROR_BUDGET, MARGIN, WIDTH_BUDGET, Rejected, certify, flatten, native_trace, write_cases,
)
from e1im_case_fixtures import fixtures
from e1m_limiter_oracle import words


KEY = "euler_interval_trajectory_certification"
METHODS = {"forward-euler": "fe", "ssprk3": "ssprk3"}
FLAGS = ("--e1e-budget", f"1/{2**38}", "--e1e-width", f"1/{2**48}")
LEGACY = ("--e1-budget", f"1/{2**32}", "--e1s-budget", f"1/{2**32}",
          "--e1i-budget", f"1/{2**44}", "--e1i-width", f"1/{2**56}")
BASELINE = "1cc3a42f38a24d7f77d655106a185441ac805ace"
CONTRACT = "aff45e8749c0068c22e80e5b5c8e348fff3dad29"


def decode(word):
    return struct.unpack("<d", int(word).to_bytes(8, "little"))[0]


def states(flat):
    return list(zip(*[iter(map(decode, flat))] * 3, strict=True))


def replay(payload, revision, executable_hash):
    if (payload["claimed_build_revision"], payload["executable_sha256"]) != (revision, executable_hash):
        raise ValueError("build-identity")
    if (payload["model"], payload["reconstruction"], payload["mesh"]) != ("euler", "first-order", "uniform"):
        raise ValueError("scope")
    method = METHODS[payload["integrator"]]
    dx, gamma, cfl, cfl_max = (decode(payload[f"{key}_word"]) for key in ("dx", "gamma", "cfl", "cfl_max"))
    assert dx >= MARGIN and gamma > 1 and 0 < cfl <= cfl_max
    assert payload["precision"] == 80 and payload["contract_revision"] == CONTRACT
    assert all(Fraction(payload[f"{key}_margin"]) == MARGIN for key in ("dx", "density", "pressure"))
    assert Fraction(payload["width_budget"]) == WIDTH_BUDGET
    assert Fraction(payload["error_budget"]) == ERROR_BUDGET
    initial = states(payload["initial_words"])
    timesteps = [decode(step["dt_word"]) for step in payload["trace"]]
    outputs = [states(step["output_words"]) for step in payload["trace"]]
    assert len(outputs) == payload["steps"]
    reports = certify(method, dx, timesteps, initial, outputs, gamma)
    if any(words(flatten(a)) != words(flatten(b)) for a, b in zip(
            native_trace(method, dx, timesteps, initial, gamma), outputs, strict=True)):
        raise ValueError("word-binding")
    assert Fraction(payload["maximum_width"]) == max(width for _, width, _ in reports)
    assert Fraction(payload["maximum_bound"]) == max(bound for _, _, bound in reports)


def case_replay(fv1d, revision, root):
    digest = hashlib.sha256(fv1d.read_bytes()).hexdigest()
    write_cases(root)

    def invoke(case, *flags, name=None, output=True, claimed=revision):
        directory = root / (name or f"{case.stem}-run")
        command = [fv1d, "--case", case, *flags]
        if output:
            command += ["--output", directory]
        result = subprocess.run(command, env={**os.environ, "CFDLEAN_REVISION": claimed},
                                capture_output=True, text=True, timeout=180)
        return directory, result

    def completed(case, *flags, name=None):
        output, run = invoke(case, *flags, name=name)
        assert run.returncode == 0, (case, run.stderr)
        return output, json.loads((output / "run.json").read_text())

    for path in sorted(root.glob("e1e-*.json")):
        directory, manifest = completed(path, *FLAGS)
        payload = manifest[KEY]
        assert payload["steps"] == manifest["steps"]
        assert payload["steps"] == len(payload["trace"])
        assert len(list((directory / "snapshots").glob("*.csv"))) <= 2
        status = (payload["status"], payload["reason"], payload["failing_prefix"])
        if "-vacuum-" in path.name:
            expected = ("rejected", "invalid-parameters", 1)
        elif "-cfl-0.5-" in path.name:
            expected = ("rejected", "width-budget", 19 if path.stem.endswith("-fe") else 11)
        elif path.stem.endswith("-zero"):
            expected = ("rejected", "resource-limit", 0)
        else:
            expected = ("accepted", None, None)
        assert status == expected, (path, status)
        if expected[0] == "accepted":
            replay(payload, revision, digest)
        else:
            assert payload["maximum_width"] is None and payload["maximum_bound"] is None
            try:
                replay(payload, revision, digest)
            except Rejected as exc:
                assert exc.args == expected[1:], (path, exc.args)
            else:
                raise AssertionError(f"oracle accepted {path}")
        print(f"E1E compiled case {path.stem}: {status}, max width {payload['maximum_width']}, "
              f"max bound {payload['maximum_bound']}")

    hull_case = root / "e1e-wave-ssprk3.json"
    _, manifest = completed(hull_case, *FLAGS, name="negative-control-source")
    good = manifest[KEY]
    wrong = "1" * 40 if revision == "0" * 40 else "0" * 40
    try:
        replay(good, wrong, digest)
    except ValueError as exc:
        assert str(exc) == "build-identity"
    else:
        raise AssertionError("incorrect expected revision passed")
    for replacement, reason in ((str(0x7ff0000000000000), "nonfinite"),
                                (str(int(good["trace"][1]["output_words"][2]) ^ 1 << 63), "word-binding")):
        bad = deepcopy(good)
        bad["trace"][1]["output_words"][2] = replacement
        try:
            replay(bad, revision, digest)
        except Rejected as exc:
            assert exc.args == (reason, 2)
        else:
            raise AssertionError(f"tampered energy passed: {reason}")

    for name, args, output, message in (
        ("missing-width", FLAGS[:2], True, "--e1e-budget requires --e1e-width"),
        ("missing-budget", FLAGS[2:], True, "--e1e-width requires --e1e-budget"),
        ("missing-output", FLAGS, False, "--e1e-budget and --e1e-width require --output"),
        ("missing-revision", FLAGS, True, "CFDLEAN_REVISION"),
    ):
        folder, run = invoke(hull_case, *args, name=name, output=output,
                             claimed="" if name == "missing-revision" else revision)
        assert run.returncode != 0 and not run.stdout and message in run.stderr, run
        assert not folder.exists()

    for name, changes, reason in (
        ("mesh", {"mesh": {"cells": 16, "grading": {"kind": "widths", "values": [0.0625] * 16}}},
         "requires-uniform-mesh"),
        ("reconstruction", {"scheme": {"reconstruction": "muscl", "limiter": "none"}},
         "requires-first-order-reconstruction"),
        ("integrator", {"time": {"integrator": "ssprk2", "policy": "fixed", "steps": 2,
                                 "cfl": 0.01, "cfl_max": 0.9}}, "requires-fe-or-ssprk3"),
    ):
        scope_case = root / f"scope-{name}.json"
        scope_case.write_text(json.dumps(json.loads(hull_case.read_text()) | changes))
        _, manifest = completed(scope_case, *FLAGS)
        payload = manifest[KEY]
        assert (payload["status"], payload["reason"], payload["failing_prefix"]) == ("out-of-scope", reason, None)
    coexist = root / "scope-burgers.json"
    coexist.write_text(json.dumps(dict(fixtures())["default-limiter.json"]))
    _, manifest = completed(coexist, *FLAGS, *LEGACY)
    cert = manifest[KEY]
    assert (cert["status"], cert["reason"], cert["failing_prefix"]) == ("out-of-scope", "requires-euler-model", None)
    _, without = completed(coexist, *LEGACY, name="legacy-only")
    assert KEY not in without
    for key in ("certification", "trajectory_certification", "interval_trajectory_certification"):
        assert json.dumps(manifest[key]) == json.dumps(without[key]), key


def compare_baseline(fv1d, revision, lean, baseline, root):
    case = root / "scope-burgers.json"
    results = []
    for name, command, claimed, flags in (
        ("pinned-driver", [lean, f"--root={baseline.parent}", "--run", baseline], BASELINE, LEGACY),
        ("current-driver", [fv1d], revision, (*FLAGS, *LEGACY)),
    ):
        output = root / name
        run = subprocess.run([*command, "--case", case, "--output", output, *flags],
                             env={**os.environ, "CFDLEAN_REVISION": claimed},
                             capture_output=True, text=True, timeout=180)
        assert run.returncode == 0, (name, run.stderr)
        results.append(json.loads((output / "run.json").read_text()))
    for key in ("certification", "trajectory_certification", "interval_trajectory_certification"):
        a, b = (manifest[key] for manifest in results)
        for payload in (a, b):
            if "claimed_build_revision" in payload:
                payload["claimed_build_revision"] = BASELINE
            if "executable_sha256" in payload:
                payload["executable_sha256"] = ""
        assert json.dumps(a, separators=(",", ":")) == json.dumps(b, separators=(",", ":")), key
    print("Both legacy certificates and the E1I-M payload match the pinned driver after provenance substitution.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fv1d", required=True, type=Path)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--lean", required=True, type=Path)
    parser.add_argument("--baseline", required=True, type=Path)
    options = parser.parse_args()
    with TemporaryDirectory() as folder:
        root = Path(folder)
        case_replay(options.fv1d.resolve(), options.revision, root)
        compare_baseline(options.fv1d.resolve(), options.revision, options.lean, options.baseline, root)
