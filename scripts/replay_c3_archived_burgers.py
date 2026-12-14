"""Compare the compiled shared Burgers controls with their pinned pre-retirement checkout."""

from pathlib import Path
import hashlib
import json
import subprocess
import sys
import time

import replay_e1_shared_interval as interval
import replay_e1_shared_ssprk3 as ssprk3
import replay_u5_shadow as shadow


ARCHIVE = "ff92cd9e905451a08dec6e4baefcd24bdb298c78"
ARCHIVE_TREE = "66b651a5590c067c1c6b1a9584a7de70b10f9f9e"
TARGETS = (
    "e1SharedReplay", "e1SharedPropagationReplay", "e1SharedSSPRK3Replay",
    "e1SharedIntervalReplay", "e1DirectIntervalReplay", "e1ShadowBurgersReplay",
)


def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def output(root, *command, timeout=180):
    return subprocess.check_output(command, cwd=root, text=True, timeout=timeout).strip()


def binary(root, target):
    return root / ".lake/build/bin" / target


def source(root):
    if output(root, "git", "status", "--porcelain", "--untracked-files=no"):
        raise ValueError(f"{root} has modified tracked files")
    return {
        "revision": output(root, "git", "rev-parse", "HEAD"),
        "tree": output(root, "git", "rev-parse", "HEAD^{tree}"),
        "lean_toolchain_sha256": digest(root / "lean-toolchain"),
        "lake_manifest_sha256": digest(root / "lake-manifest.json"),
    }


def split_cost(rows):
    observed = [row["checker_ns"] for row in rows]
    if any(type(value) is not int or value < 0 for value in observed):
        raise ValueError("Invalid checker timings")
    return interval.without(rows, "checker_ns"), observed


def observations(root, centers, *, archived=False):
    measurements = {}
    report = {}
    # Historical executables can use the unmaterialized reference evaluator.
    # The candidate retains the regular replay deadline.
    timeout = 900 if archived else 180
    for target in TARGETS:
        command = [binary(root, target)]
        started = time.monotonic()
        print(f"{root.name}: starting {target} with {timeout}s deadline", file=sys.stderr, flush=True)
        if target == "e1SharedIntervalReplay":
            raw = interval.compiled_observation(output(root, *command, "--measure", timeout=timeout))
            raw["cost"], measurements[target] = split_cost(raw["cost"])
        elif target == "e1ShadowBurgersReplay":
            raw = json.loads(output(root, *command, centers, timeout=timeout))
            shadow.check_compiled(raw)
            rows = {name: raw[name] for name in shadow.CASES}
            stable, times = split_cost(rows.values())
            measurements[target] = dict(zip(rows, times, strict=True))
            raw.update(zip(rows, stable, strict=True))
        else:
            raw = json.loads(output(root, *command, timeout=timeout))
        report[target] = raw
        print(f"{root.name}: {target} completed in {time.monotonic() - started:.2f}s",
              file=sys.stderr, flush=True)
    return report, measurements


def main(archive, report):
    live = Path.cwd()
    historical = source(archive)
    current = source(live)
    if (historical["revision"], historical["tree"]) != (ARCHIVE, ARCHIVE_TREE):
        raise ValueError("Burgers replay archive does not match the pinned commit and tree")
    if any(current[field] != historical[field] for field in ("lean_toolchain_sha256", "lake_manifest_sha256")):
        raise ValueError("Archive and candidate dependency inputs differ")

    report.mkdir()
    centers = report / "external-centers.json"
    centers.write_bytes(shadow.fixture())
    live_controls, live_cost = observations(live, centers)
    archived_controls, archived_cost = observations(archive, centers, archived=True)
    archive_words = json.loads(output(archive, binary(archive, "e1NativeReplay")).removeprefix("#"))
    expected = [0x3FEAAAAAAAAAAAAB, 0x3FF1555555555556, 0x3FF1555555555555]
    if not archive_words == live_controls["e1SharedReplay"]["output_words"] == expected:
        raise ValueError("Archived E1 words differ from the live shared output")
    for target in TARGETS:
        if archived_controls[target] != live_controls[target]:
            raise ValueError(f"Archived and current numerical observations differ for {target}")

    archived_interval = interval.compiled_observation(
        output(archive, binary(archive, "e1IntervalReplay"), "--measure", timeout=900))
    oracle = interval.oracle_observation(output(live, "python3", interval.ORACLE))
    interval.compare_observations(archived_interval, live_controls["e1SharedIntervalReplay"], oracle)
    legacy_ssprk3 = output(archive, binary(archive, "e1SSPRK3Replay"), timeout=900)
    if legacy_ssprk3 != "E1S verified all 30 stage words, both prefix bounds and the rejection cases":
        raise ValueError("Archived SSPRK3 controls did not report the frozen success verdict")
    ssp_reference = ssprk3.oracle_observation(output(live, "python3", ssprk3.ORACLE))
    ssp_observed = ssprk3.normalize(live_controls["e1SharedSSPRK3Replay"])
    if ssp_reference != {key: ssp_observed[key] for key in ssp_reference}:
        raise ValueError("Current SSPRK3 stage words or prefix bounds differ from the independent oracle")
    (report / "archived-ssprk3.txt").write_text(legacy_ssprk3 + "\n")

    (report / "observations.json").write_text(json.dumps(live_controls, indent=2, sort_keys=True) + "\n")
    (report / "timings.json").write_text(json.dumps(
        {"archive": archived_cost, "live": live_cost}, indent=2, sort_keys=True) + "\n")
    metadata = {
        "archive": historical | {"executables": {
            target: digest(binary(archive, target)) for target in (*TARGETS, "e1NativeReplay", "e1IntervalReplay", "e1SSPRK3Replay")}},
        "live": current | {"executables": {target: digest(binary(live, target)) for target in TARGETS}},
        "lean": output(live, "lean", "--version"),
        "external_centers_sha256": digest(centers),
        "observations_sha256": digest(report / "observations.json"),
        "archived_ssprk3_sha256": digest(report / "archived-ssprk3.txt"),
        "archived_ssprk3_controls_sha256": digest(archive / "benchmarks/E1SSPRK3Replay.lean"),
    }
    (report / "provenance.json").write_text(json.dumps(metadata, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
