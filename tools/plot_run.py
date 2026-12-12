#!/usr/bin/env python3
"""Plot scalar series from saved CFD_Lean runs as dependency-free SVG."""
import argparse
from html import escape
from pathlib import Path

from run_data import Run, finite


def write_svg(path, series, xlabel, ylabel):
    """Render labelled polylines with a linear scale."""
    colors = ["#165db5", "#c94135", "#15806e", "#8247a0", "#9b6418"]
    points = [point for _, values in series for point in values]
    if not points:
        raise ValueError("no samples for this plot")
    xs, ys = zip(*points, strict=True)
    xmin, xmax = min(xs), max(xs)
    ymin, ymax = min(ys), max(ys)
    if xmin == xmax:
        xmin, xmax = xmin - 0.5, xmax + 0.5
    if ymin == ymax:
        half = max(abs(ymin) * 0.05, 0.5)
        ymin, ymax = ymin - half, ymax + half
    width, height = 900, 470 + 22 * len(series)
    svg = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
           f'viewBox="0 0 {width} {height}">',
           '<rect width="100%" height="100%" fill="white"/>',
           '<g font-family="sans-serif" font-size="13" fill="#17202a">']

    def label(x, y, text, anchor="start"):
        svg.append(f'<text x="{x:g}" y="{y:g}" text-anchor="{anchor}">{escape(text)}</text>')

    for i in range(6):
        fraction = i / 5
        x = 96 + fraction * 740
        y = 380 - fraction * 330
        svg.append(f'<path d="M{x:g},50V380 M96,{y:g}H836" stroke="#dee3eb"/>')
        label(x, 402, f"{xmin + fraction * (xmax - xmin):.6g}", "middle")
        label(87, y + 4, f"{ymin + fraction * (ymax - ymin):.6g}", "end")
    label(96, 30, ylabel)
    label(466, 430, xlabel, "middle")
    for i, (name, values) in enumerate(series):
        color = colors[i % len(colors)]
        coords = [(96 + (x - xmin) / (xmax - xmin) * 740,
                   380 - (y - ymin) / (ymax - ymin) * 330) for x, y in values]
        if coords:
            svg.append('<polyline fill="none" stroke="' + color + '" stroke-width="2" points="' +
                       " ".join(f"{x:.3f},{y:.3f}" for x, y in coords) + '"/>')
            if len(coords) == 1:
                x, y = coords[0]
                svg.append(f'<circle cx="{x:.3f}" cy="{y:.3f}" r="4" fill="{color}"/>')
        y = 453 + i * 22
        svg.append(f'<path d="M96,{y - 4}H122" stroke="{color}" stroke-width="3"/>')
        label(130, y, name)
    svg.append("</g></svg>")
    path.write_text("\n".join(svg) + "\n", encoding="utf-8")


def spatial(run, snapshot, variable):
    if run.dimension != 1:
        raise ValueError("solution plots require a 1D mesh. Use export_vtk.py for 2D.")
    values = run.values(snapshot, variable)
    series = []
    for cell in sorted(values, key=lambda i: finite(run.mesh[i]["x"])):
        row = run.mesh[cell]
        x, half_width = finite(row["x"]), finite(row["measure"]) / 2
        series.extend([(x - half_width, values[cell]), (x + half_width, values[cell])])
    return f"{run.label()} t={snapshot.time:.10g}, step {snapshot.step}", series


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--time", type=finite, action="append", help="plot the snapshot nearest this time (repeatable)")
    selection.add_argument("--step", type=int, action="append", help="plot this exact saved step (repeatable)")
    parser.add_argument("--variable", help="conservative column or Euler velocity, y_velocity, speed, pressure")
    parser.add_argument("--diagnostic", help="plot this column of diagnostics.csv against physical time")
    parser.add_argument("--compare", type=Path, help="overlay a second run")
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--save", type=Path, help="output SVG path")
    output.add_argument("--frames", type=Path, help="write one SVG per snapshot to a new directory")
    args = parser.parse_args()
    if args.step and any(step < 0 for step in args.step):
        parser.error("--step requires a nonnegative saved step")
    if args.frames and (args.time or args.step or args.diagnostic or args.compare):
        parser.error("--frames writes the full spatial sequence for one run")
    if args.diagnostic and (args.time or args.step or args.variable):
        parser.error("--diagnostic uses the full time series")
    try:
        run = Run(args.run)
        variable = args.variable or run.components[0]
        other = [Run(args.compare)] if args.compare else []
        if other and (run.dimension != other[0].dimension or run.manifest["model"] != other[0].manifest["model"]):
            raise ValueError("comparison needs the same model and dimension")
        if args.frames:
            if run.dimension != 1:
                raise ValueError("frames require a 1D mesh")
            run.values(run.snapshot(0), variable)
            args.frames.mkdir(parents=True)
            for step in sorted(run.paths):
                write_svg(args.frames / f"frame_{step:06d}.svg", [spatial(run, run.snapshot(step), variable)],
                          "x", variable)
        elif args.diagnostic:
            series = [(r.label(), [(t, finite(row[args.diagnostic]))
                                   for t, row in zip(r.times, r.history, strict=True)
                                   if row[args.diagnostic] != ""]) for r in [run, *other]]
            write_svg(args.save or run.path / "diagnostic.svg", series, "time", args.diagnostic)
        else:
            runs = [run, *other]
            if args.step:
                for r in runs:
                    missing = [step for step in args.step if step not in r.paths]
                    if missing:
                        raise ValueError(f"{r.path}: missing saved step(s) {', '.join(map(str, missing))}")
                series = [spatial(r, r.snapshot(step), variable) for step in args.step for r in runs]
            else:
                series = [spatial(r, r.at_time(time), variable) for time in (args.time or [None]) for r in runs]
            write_svg(args.save or run.path / "solution.svg", series, "x", variable)
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.exit(2, f"plot_run: {error}\n")


if __name__ == "__main__":
    main()
