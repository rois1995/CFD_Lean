#!/usr/bin/env python3
"""Export a saved CFD_Lean 2D snapshot as legacy ASCII VTK cell data."""
import argparse
from pathlib import Path

from run_data import Run, finite


def export(run, snapshot, path):
    if run.dimension != 2:
        raise ValueError("VTK export requires a 2D mesh")
    vertices = {}
    cells = []
    ids = sorted(run.mesh)
    for cell in ids:
        polygon = [tuple(map(finite, pair.split())) for pair in run.mesh[cell]["vertices"].split("|")]
        if len(polygon) < 3 or any(len(point) != 2 for point in polygon):
            raise ValueError(f"cell {cell} needs an ordered polygon")
        cells.append([vertices.setdefault(point, len(vertices)) for point in polygon])
    with path.open("w", encoding="ascii", newline="\n") as file:
        print("# vtk DataFile Version 3.0", f"CFD_Lean step {snapshot.step}, time {snapshot.time:.17g}",
              "ASCII", "DATASET POLYDATA", f"POINTS {len(vertices)} double", sep="\n", file=file)
        for x, y in vertices:
            print(f"{x:.17g} {y:.17g} 0", file=file)
        print(f"POLYGONS {len(cells)} {sum(len(cell) + 1 for cell in cells)}", file=file)
        for cell in cells:
            print(len(cell), *cell, file=file)
        print(f"CELL_DATA {len(ids)}", file=file)
        for name, kind, values in [
            ("cell_id", "int", ids),
            ("measure", "double", [finite(run.mesh[cell]["measure"]) for cell in ids]),
            *((name, "double", [snapshot.state[cell][name] for cell in ids]) for name in run.components),
        ]:
            print(f"SCALARS {name} {kind} 1\nLOOKUP_TABLE default", file=file)
            for value in values:
                print(f"{value:.17g}", file=file)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("--time", type=finite, help="snapshot nearest this time (default: final)")
    parser.add_argument("--save", type=Path, help="output VTK path")
    args = parser.parse_args()
    try:
        run = Run(args.run)
        export(run, run.at_time(args.time), args.save or run.path / "solution.vtk")
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.exit(2, f"export_vtk: {error}\n")


if __name__ == "__main__":
    main()
