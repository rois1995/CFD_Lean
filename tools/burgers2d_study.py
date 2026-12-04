"""Run and replay the frozen empirical periodic Burgers study."""
import argparse
import csv
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import subprocess
from xml.sax.saxutils import escape

from export_vtk import export
from periodic_convergence import study
from run_data import Run, finite


ROOT = Path(__file__).resolve().parents[1]
SIZES = [16, 32, 64, 128]


def render(run, snapshot, target):
    """Render the saved cell polygons and means with a common color scale."""
    polygons = {i: [tuple(map(finite, p.split())) for p in cell["vertices"].split("|")]
                for i, cell in run.mesh.items()}
    xmin = min(x for poly in polygons.values() for x, _ in poly)
    xmax = max(x for poly in polygons.values() for x, _ in poly)
    scale = 480
    width = math.ceil((xmax - xmin) * scale) + 32
    with target.open("w", encoding="utf-8") as file:
        print(f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="540" '
              f'viewBox="0 0 {width} 540">', file=file)
        print('<rect width="100%" height="100%" fill="white"/>', file=file)
        caption = escape(f"Periodic Burgers at t={snapshot.time:.6f}    color scale 0.75–1.25")
        print(f'<text x="16" y="23" font-family="sans-serif" font-size="15">{caption}</text>', file=file)
        for i, poly in polygons.items():
            fraction = min(1.0, max(0.0, 2 * (snapshot.state[i]["u"] - 0.75)))
            red, blue = round(32 + 211 * fraction), round(222 - 189 * fraction)
            points = " ".join(f"{16 + (x-xmin)*scale:.6f},{40 + (1-y)*scale:.6f}" for x, y in poly)
            print(f'<polygon points="{points}" fill="rgb({red},90,{blue})" '
                  f'stroke="rgb({red},90,{blue})" stroke-width="0.15"/>', file=file)
        print("</svg>", file=file)


def compare_table(records, expected_path):
    with expected_path.open(newline="") as file:
        expected = list(csv.DictReader(file))
    names = {row["case"] for row in records}
    expected = [row for row in expected if row["case"] in names]
    if len(records) != len(expected):
        raise ValueError("study replay row count changed")
    for row, frozen in zip(records, expected, strict=True):
        if row["case"] != frozen["case"]:
            raise ValueError(f"{row['case']}: study replay case order changed")
        for key in ("n", "steps", "time"):
            if row[key] != finite(frozen[key]):
                raise ValueError(f"{row['case']}: study replay {key} changed")
        for key, tolerance in (("l1", 1e-12), ("linf", 1e-12), ("order_l1", 1e-9), ("order_linf", 1e-9)):
            if (row[key] is None) != (frozen[key] == "") or (
                    row[key] is not None and abs(row[key] - finite(frozen[key])) > tolerance):
                raise ValueError(f"{row['case']}: study replay {key} exceeded {tolerance}")


def run_study(directory, solver, revision, selected=None):
    directory.mkdir()
    smooth = sorted((ROOT / "cases").glob("burgers2d-sine*.json"), key=lambda path: path.stem)
    shock_case = ROOT / "cases/burgers2d-shock-sheared-bj.json"
    if selected is not None and selected not in [*smooth, shock_case]:
        raise ValueError(f"{selected}: expected a committed Burgers study case")
    records = []
    for case in smooth if selected is None else [case for case in smooth if case == selected]:
        target = directory / case.stem
        study(target, solver, case, SIZES, revision)
        report = json.loads((target / "convergence.json").read_text())
        records.extend({"case": case.stem, **row} for row in report["results"])
    if records:
        baseline = ROOT / "reviews/MD-BURGERS-2D/Study.csv"
        if baseline.is_file():
            compare_table(records, baseline)
        with (directory / "study.csv").open("w", newline="") as file:
            writer = csv.DictWriter(file, fieldnames=records[0])
            writer.writeheader()
            writer.writerows(records)

    info = {"revision": revision, "runner": platform.platform(),
            "runner_image": os.environ.get("ImageVersion"),
            "toolchain": subprocess.check_output(["lean", "--version"], text=True).strip(),
            "solver_sha256": hashlib.sha256(solver.read_bytes()).hexdigest()}
    if selected is None or selected == shock_case:
        info.update(shock_study(directory, solver, revision, shock_case))
    (directory / "provenance.json").write_text(json.dumps(info, indent=2) + "\n")


def shock_study(directory, solver, revision, case):
    shock = directory / "shock"
    args = [str(solver), "--case", str(case), "--cells", "64", "--snapshot-every", "20", "--output", str(shock)]
    subprocess.run(args, check=True, env=os.environ | {"CFDLEAN_REVISION": revision})
    run = Run(shock)
    crossing = 2 / (math.pi * 1.5)
    before = max(i for i in run.paths if run.times[i] < crossing)
    after = min(i for i in run.paths if run.times[i] > crossing)
    frames = []
    for label, step in (("before", before), ("after", after), ("final", run.manifest["steps"])):
        frame = run.snapshot(step)
        export(run, frame, directory / f"{label}.vtk")
        render(run, frame, directory / f"{label}.svg")
        frames.append({"name": label, "step": step, "time": frame.time})
    return {"argv": args, "frames": frames, "crossing_time": crossing,
            "shock_case_sha256": hashlib.sha256(case.read_bytes()).hexdigest(),
            "shock_run_summary": run.manifest["run_summary"]}



if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--solver", type=Path, default=ROOT / ".lake/build/bin/fv2d")
    parser.add_argument("--revision", required=True)
    parser.add_argument("--case", type=Path, help="run one committed Burgers study case")
    args = parser.parse_args()
    run_study(args.directory.resolve(), args.solver.resolve(), args.revision,
              args.case.resolve() if args.case else None)
