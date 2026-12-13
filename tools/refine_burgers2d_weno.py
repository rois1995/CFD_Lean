#!/usr/bin/env python3
"""Extend the periodic Burgers study with one native WENO run."""

import argparse
import hashlib
import json
from pathlib import Path
import platform
import resource
import shutil
import subprocess
import time
import os
from tempfile import TemporaryDirectory

from convergence import measurements
from fv_parity_study import SCENARIOS, check_run, conservation, exact_burgers, make_case
from run_data import Run

REVISION = "f33ea9ec8c11faca9a0625b65732b66afb66db97"
DRIVER_SHA256 = "ef3db0e978334de5cb9f2553a68c61d653ade6a43ad30bf2762ec7224751743a"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("n", type=int, choices=[96, 192])
    parser.add_argument("cfl", type=float, choices=[.12, .06])
    args = parser.parse_args()
    solver, output = args.solver.resolve(), args.output.resolve()
    with solver.open("rb") as file:
        driver_hash = hashlib.file_digest(file, "sha256").hexdigest()
    if driver_hash != DRIVER_SHA256:
        raise ValueError(f"incorrect driver hash {driver_hash}")
    output.mkdir()
    scenario = SCENARIOS["burgers-2d"]
    case = make_case(scenario, "weno", args.n, scenario.smooth_time, args.cfl, False)
    case_path = output / "case.json"
    case_path.write_text(json.dumps(case, indent=2) + "\n", encoding="utf-8")
    print(f"Starting Burgers WENO at {args.n}², CFL {args.cfl}, t={scenario.smooth_time}", flush=True)
    with TemporaryDirectory(prefix="burgers2d-weno-") as temporary:
        native = Path(temporary) / "run"
        command = [str(solver), "--case", str(case_path), "--output", str(native), "--snapshot-every", "1000000000"]
        start = time.monotonic()
        with (output / "driver.log").open("w", encoding="utf-8") as log:
            subprocess.run(command, env=os.environ | {"CFDLEAN_REVISION": REVISION}, stdout=log,
                           stderr=subprocess.STDOUT, check=True, timeout=9600)
        elapsed = time.monotonic() - start
        peak_rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        run = Run(native)
        check_run(run, scenario, case, case_path, "weno", REVISION)
        final = run.at_time()
        error = list(measurements(run, exact_burgers(args.n, 2, final.time), final, elapsed))[0]
        label = f"smooth-weno-{args.n}-cfl-{args.cfl}"
        balances = conservation(run, final, label, "weno")[0]
        for name in ("run.json", "diagnostics.csv", "mesh.csv"):
            shutil.copyfile(native / name, output / name)
        for step, name in ((0, "initial.csv"), (final.step, "final.csv")):
            shutil.copyfile(run.paths[step], output / name)
    report = {"run": label, "n": args.n, "cfl": args.cfl, "revision": REVISION, "solver_sha256": driver_hash,
              "peak_rss_kib": peak_rss, "platform": platform.platform(), "runner_image": os.environ.get("ImageVersion"),
              "error": error, "conservation": balances}
    print(json.dumps(report), flush=True)
    (output / "refinement.json").write_text(json.dumps(report, indent=2, allow_nan=False) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
