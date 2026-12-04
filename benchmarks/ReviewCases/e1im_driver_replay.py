"""Hosted case-only E1I-M controls and independent replay of accepted evidence."""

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

from e1im_case_fixtures import fixtures
from e1im_muscl_oracle import METHODS, ROUNDED_STATE, enclosure, native_trace
from e1m_limiter_oracle import LIMITERS, words


NAMES = dict(zip(("none", "minmod", "mc", "superbee", "vanleer", "vanalbada"), LIMITERS, strict=True))
MANIFEST_METHODS = {"forward-euler": "fe", "ssprk2": "ssprk2", "ssprk3": "ssprk3"}
FLAGS = ("--e1i-budget", f"1/{2**44}", "--e1i-width", f"1/{2**56}")
LEGACY = ("--e1-budget", f"1/{2**32}", "--e1s-budget", f"1/{2**32}")
KEY = "interval_trajectory_certification"
SCOPE_REASONS = {
    "scope-first-order.json": "requires-muscl-reconstruction",
    "scope-weno.json": "weno-out-of-scope",
    "scope-widths.json": "requires-uniform-mesh",
    "scope-euler.json": "requires-burgers-model",
}


def decode(word):
    return struct.unpack("<d", int(word).to_bytes(8, "little"))[0]


def verify_accepted(payload, revision, executable_hash):
    if (payload["claimed_build_revision"], payload["executable_sha256"]) != (revision, executable_hash):
        raise ValueError("build-identity")
    if (payload["model"], payload["reconstruction"], payload["mesh"]) != ("burgers", "muscl", "uniform"):
        raise ValueError("scope")
    assert payload["status"] == "accepted" and payload["failing_prefix"] is None
    assert payload["reason"] is None and payload["precision"] == 80
    assert payload["contract_revision"] == "7b178be0a229b460597a247526608ed09c5519dd"
    initial = tuple(map(decode, payload["initial_words"]))
    widths = payload["width_words"]
    assert widths and len(widths) == len(initial) and len(set(widths)) == 1
    dx = decode(widths[0])
    ts = [decode(step["dt_word"]) for step in payload["trace"]]
    observed = [tuple(map(decode, step["output_words"])) for step in payload["trace"]]
    assert len(ts) == payload["steps"] and all(len(row) == len(initial) for row in observed)
    if payload["limiter"] not in NAMES or payload["integrator"] not in MANIFEST_METHODS:
        raise ValueError("scope")
    limiter = NAMES[payload["limiter"]]
    method = MANIFEST_METHODS[payload["integrator"]]
    replay = native_trace(limiter, method, dx, ts, initial)
    if any(words(old) != words(new) for old, new in zip(observed, replay, strict=True)):
        raise ValueError("word-binding")
    reports = enclosure(limiter, method, dx, ts, initial, observed)
    assert Fraction(payload["maximum_width"]) == max(width for _, width, _ in reports)
    assert Fraction(payload["maximum_bound"]) == max(bound for _, _, bound in reports)
    assert Fraction(payload["maximum_width"]) <= Fraction(payload["width_budget"])
    assert Fraction(payload["maximum_bound"]) <= Fraction(payload["error_budget"])


def verify_native_replay(path):
    records = [json.loads(line) for line in path.read_text().splitlines() if line.startswith("{")]
    assert len(records) == 18
    assert {(r["limiter"], r["method"]) for r in records} == {(l, m) for l in LIMITERS for m in METHODS}
    for record in records:
        observed = [words(tuple(map(decode, row))) for row in record["words"]]
        expected = [words(row) for row in native_trace(record["limiter"], record["method"], 3,
                                                       [0.0625, 0.03125], ROUNDED_STATE)]
        assert observed == expected, record


def expect_bad(reason, callback):
    try:
        callback()
    except ValueError as exc:
        assert str(exc) == reason, exc
    else:
        raise AssertionError(f"expected {reason}")


def run_cases(driver, revision, root):
    executable_hash = hashlib.sha256(driver.read_bytes()).hexdigest()
    env = {**os.environ, "CFDLEAN_REVISION": revision}

    def run(case, *args, name=None, output=True):
        directory = root / (name or f"{case.stem}-run")
        command = [driver, "--case", case, *args]
        if output:
            command += ["--output", directory]
        result = subprocess.run(command, env=env, text=True, capture_output=True, timeout=120)
        return directory, result

    def completed(case, *args, name=None):
        directory, result = run(case, *args, name=name)
        assert result.returncode == 0, (case, result.stderr)
        return json.loads((directory / "run.json").read_text())

    for filename, case in fixtures():
        path = root / filename
        path.write_text(json.dumps(case, indent=2) + "\n")
        args = (*FLAGS, *LEGACY) if filename == "default-limiter.json" else FLAGS
        run_manifest = completed(path, *args)
        payload = run_manifest[KEY]
        assert payload["steps"] == case["time"]["steps"] == run_manifest["steps"]
        assert payload["claimed_build_revision"] == revision and payload["executable_sha256"] == executable_hash
        if filename in SCOPE_REASONS:
            assert (payload["status"], payload["reason"], payload["failing_prefix"]) == (
                "out-of-scope", SCOPE_REASONS[filename], None)
        elif filename.startswith("plateau-"):
            assert (payload["status"], payload["reason"], payload["failing_prefix"]) == (
                "rejected", "undecided-sign", 2)
        else:
            assert run_manifest["snapshot_every"] == 4
            verify_accepted(payload, revision, executable_hash)
        if payload["status"] != "accepted":
            assert payload["maximum_width"] is None and payload["maximum_bound"] is None
        if filename == "default-limiter.json":
            assert payload["limiter"] == "none"
            old = completed(path, *LEGACY, name="default-legacy-only")
            assert KEY not in old
            for key in ("certification", "trajectory_certification"):
                before = json.dumps(old[key], separators=(",", ":"), ensure_ascii=False)
                after = json.dumps(run_manifest[key], separators=(",", ":"), ensure_ascii=False)
                assert before == after
                assert old[key]["status"] == "out-of-scope"
            wrong = "1" * 40 if revision == "0" * 40 else "0" * 40
            expect_bad("build-identity", lambda: verify_accepted(payload, wrong, executable_hash))
            tampered = deepcopy(payload)
            word = int(tampered["trace"][1]["output_words"][0])
            tampered["trace"][1]["output_words"][0] = str(word ^ (1 << 63))
            expect_bad("word-binding", lambda: verify_accepted(tampered, revision, executable_hash))
    path = root / "default-limiter.json"
    for name, args, output, message in (
        ("missing-width", FLAGS[:2], True, "--e1i-budget requires --e1i-width"),
        ("missing-budget", FLAGS[2:], True, "--e1i-width requires --e1i-budget"),
        ("missing-output", FLAGS, False, "--e1i-budget and --e1i-width require --output"),
    ):
        directory, result = run(path, *args, name=name, output=output)
        assert result.returncode == 1 and not result.stdout and message in result.stderr, result
        assert not directory.exists()
    print("E1I-M case-only driver controls passed")


def compare_legacy(driver, revision, baseline, lean, root):
    case = Path("cases/burgers-sine-e1s.json")
    manifests = []
    baseline_revision = "f380a64a615e035c7b071a01c9c461ffe8253057"
    for label, runner, build in (
        ("legacy-baseline", [lean, f"--root={baseline.parent}", "--run", baseline], baseline_revision),
        ("legacy-current", [driver], revision),
    ):
        output = root / label
        result = subprocess.run([*runner, "--case", case, "--output", output, *LEGACY],
                                env={**os.environ, "CFDLEAN_REVISION": build},
                                capture_output=True, text=True, timeout=180)
        assert result.returncode == 0, (label, result.stdout, result.stderr)
        manifests.append(json.loads((output / "run.json").read_text()))
    for key in ("certification", "trajectory_certification"):
        baseline_payload, current_payload = (m[key] for m in manifests)
        for payload in (baseline_payload, current_payload):
            assert payload["status"] == "accepted", payload
            payload["claimed_build_revision"] = baseline_revision
            payload["executable_sha256"] = ""
        assert json.dumps(baseline_payload, separators=(",", ":"), ensure_ascii=False) == json.dumps(
            current_payload, separators=(",", ":"), ensure_ascii=False), key
    print("Both legacy certificate payloads match the pinned driver after provenance substitution.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fv1d", required=True, type=Path)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--replay-output", required=True, type=Path)
    parser.add_argument("--baseline", required=True, type=Path)
    parser.add_argument("--lean", required=True, type=Path)
    options = parser.parse_args()
    verify_native_replay(options.replay_output)
    with TemporaryDirectory() as directory:
        run_cases(options.fv1d.resolve(), options.revision, Path(directory))
        compare_legacy(options.fv1d.resolve(), options.revision, options.baseline.resolve(),
                       options.lean.absolute(), Path(directory))
