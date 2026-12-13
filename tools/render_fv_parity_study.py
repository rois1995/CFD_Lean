#!/usr/bin/env python3
"""Render convergence plots and synchronized native snapshots from one parity study."""

import argparse
import csv
import gzip
from itertools import groupby
import json
from pathlib import Path
import shutil
import subprocess

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import NullLocator
import numpy as np

from fv_parity_study import METHODS

LABELS = {"first": "Primo ordine + Euler esplicito", "muscl": "MUSCL van Leer + SSPRK2",
          "weno": "WENO5 + SSPRK3"}
COLORS = {"first": "#526579", "muscl": "#087f80", "weno": "#b44b25"}


def convergence(data, output, stem):
    fig, axes = plt.subplots(1, 2, figsize=(10, 4.1), layout="constrained")
    component = data["variable"]
    grids = sorted({row["n"] for row in data["convergence"]})
    for axis, norm, symbol in zip(axes, ("l1", "linf"), (r"$L^1$", r"$L^\infty$"), strict=True):
        for (method, color), marker in zip(COLORS.items(), ("s", "o", "^"), strict=True):
            selected = [r for r in data["convergence"] if r["method"] == method and r["component"] == component]
            order = selected[-1][f"order_{norm}"]
            label = LABELS[method] if order is None else f"{LABELS[method]}  ·  p = {order:.2f}"
            axis.loglog([r["n"] for r in selected], [r[norm] for r in selected], marker=marker,
                        color=color, label=label, linewidth=1.8, markersize=5)
        axis.set_xscale("log", base=2)
        axis.set_xticks(grids, labels=[str(n) for n in grids])
        axis.xaxis.set_minor_locator(NullLocator())
        axis.set(xlabel="Celle per direzione", ylabel=f"Errore {symbol}")
        axis.grid(which="major", linewidth=.45, alpha=.45)
        axis.legend(frameon=False, loc="best", fontsize=8)
    title = f"{data['model'].capitalize()} {data['dimension']}D"
    variable = "densità" if component == "density" else "u"
    target = data["convergence"][0]["final_time"]
    fig.suptitle(f"{title} · convergenza di {variable} a t = {target:g}", fontsize=14)
    fig.savefig(output / f"{stem}-convergenza.png", dpi=185, facecolor="white")
    fig.savefig(output / f"{stem}-convergenza.svg", facecolor="white")
    plt.close(fig)


def read_frames(source, variable, cells):
    times, frames = [], []
    with gzip.open(source, "rt", newline="", encoding="utf-8") as file:
        for _, group in groupby(csv.DictReader(file), key=lambda row: row["step"]):
            rows = list(group)
            if [int(row["cell_id"]) for row in rows] != list(range(cells)):
                raise ValueError(f"bad frame layout in {source}")
            times.append(float(rows[0]["time"]))
            if any(float(row["time"]) != times[-1] for row in rows):
                raise ValueError(f"inconsistent frame time in {source}")
            frames.append([float(row[variable]) for row in rows])
    values = np.asarray(frames)
    if len(times) < 2 or any(b <= a for a, b in zip(times, times[1:])) or not np.isfinite(values).all():
        raise ValueError(f"invalid frame series in {source}")
    return np.asarray(times), values


def closest(times, time):
    insertion = min(len(times) - 1, int(np.searchsorted(times, time)))
    return min((max(0, insertion - 1), insertion), key=lambda i: (abs(times[i] - time), i))


def video(data, source, output, stem, ffmpeg):
    videos = {record["method"]: record for record in data["videos"]}
    dim, variable = data["dimension"], data["variable"]
    size = videos["first"]["cells_per_axis"]
    series = {key: read_frames(source / videos[key]["run"] / "frames.csv.gz", variable, size**dim)
              for key in METHODS}
    end = videos["first"]["final_time"]
    for key, (times, _) in series.items():
        if times[0] != 0 or times[-1] != end or len(times) != videos[key]["snapshots"]:
            raise ValueError(f"incomplete frame times for {key}")
    bounds = [min(values.min() for _, values in series.values()), max(values.max() for _, values in series.values())]
    fig, axes = plt.subplots(1, 3, figsize=(12, 4), layout="constrained")
    title = fig.suptitle("", fontsize=14, fontweight="bold")
    for axis, method in zip(axes, METHODS, strict=True):
        axis.set(xlabel="x", xlim=(0, 1))
        axis.set_title(LABELS[method], color=COLORS[method], fontsize=11, loc="left")
    artists, stamps = {}, {}
    for axis, (method, (_, values)) in zip(axes, series.items(), strict=True):
        stamps[method] = axis.text(.03, .95, "", transform=axis.transAxes, ha="left", va="top",
                                   fontsize=9, color="#263840", bbox={"facecolor": "white", "alpha": .86,
                                                                     "edgecolor": "none", "pad": 3})
        if dim == 1:
            pad = (bounds[1] - bounds[0]) * .075
            axis.set(ylim=(bounds[0] - pad, bounds[1] + pad))
            axis.grid(alpha=.22, linewidth=.55)
            axis.stairs(values[0], np.linspace(0, 1, size + 1), baseline=None, linewidth=1,
                        color="#9ba5ac", linestyle="--", alpha=.85)
            artists[method] = axis.stairs(values[0], np.linspace(0, 1, size + 1), baseline=None,
                                          linewidth=2, color=COLORS[method])
        else:
            axis.set(ylim=(0, 1), ylabel="y" if axis is axes[0] else None)
            artists[method] = axis.imshow(values[0].reshape(size, size), origin="lower", extent=(0, 1, 0, 1),
                                          interpolation="nearest", cmap="viridis", vmin=bounds[0], vmax=bounds[1])
    label = "Densità" if variable == "density" else "Velocità scalare u"
    if dim == 1:
        axes[0].set_ylabel(label)
    else:
        fig.colorbar(artists["first"], ax=list(axes), label=label, shrink=.77, pad=.025)
    frames = []
    title_prefix = f"{data['model'].capitalize()} {dim}D · {size} celle per direzione"
    title.set_text(title_prefix + " · t = 0.000")
    fig.set_dpi(105)
    fig.canvas.draw()
    fig.set_layout_engine("none")
    # Keep axes, grids and colorbar in a single background. Render only changing artists.
    for artist in [title, *stamps.values(), *artists.values()]:
        artist.set_animated(True)
    fig.canvas.draw()
    background = fig.canvas.copy_from_bbox(fig.bbox)
    width, height = fig.canvas.get_width_height()
    target = output / f"{stem}-evoluzione.mp4"
    partial = output / f".{stem}-evoluzione.mp4"
    command = [str(ffmpeg), "-y", "-nostdin", "-loglevel", "error", "-f", "rawvideo", "-pixel_format", "rgba",
               "-video_size", f"{width}x{height}", "-framerate", "18", "-i", "pipe:0", "-an", "-threads", "1",
               "-filter_threads", "1", "-c:v", "libx264", "-preset", "fast", "-crf", "20", "-pix_fmt", "yuv420p",
               "-movflags", "+faststart", str(partial)]
    with subprocess.Popen(command, stdin=subprocess.PIPE) as encoder:
        try:
            for t in np.linspace(0, end, 150):
                actual = {"target_time": float(t)}
                fig.canvas.restore_region(background)
                title.set_text(f"{title_prefix} · t = {t:.3f}")
                fig.draw_artist(title)
                for axis, (method, (times, solutions)) in zip(axes, series.items(), strict=True):
                    index = closest(times, t)
                    state = solutions[index]
                    actual[method] = float(times[index])
                    stamps[method].set_text(f"t = {times[index]:.4f}")
                    if dim == 1:
                        artists[method].set_data(values=state)
                    else:
                        artists[method].set_data(state.reshape(size, size))
                    axis.draw_artist(artists[method])
                    axis.draw_artist(stamps[method])
                frames.append(actual)
                encoder.stdin.write(memoryview(fig.canvas.buffer_rgba()).cast("B"))
            encoder.stdin.close()
            if encoder.wait(timeout=45):
                raise subprocess.CalledProcessError(encoder.returncode, command)
        except BaseException:
            encoder.kill()
            partial.unlink(missing_ok=True)
            raise
    partial.replace(target)
    plt.close(fig)
    with (output / f"{stem}-tempi-video.csv").open("w", newline="", encoding="utf-8") as file:
        rows = csv.DictWriter(file, fieldnames=frames[0])
        rows.writeheader()
        rows.writerows(frames)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--ffmpeg", default=shutil.which("ffmpeg"))
    args = parser.parse_args()
    if args.ffmpeg is None:
        parser.error("FFmpeg is required to encode the trajectory")
    args.output.mkdir(parents=True, exist_ok=True)
    summary = json.loads((args.study / "summary.json").read_text(encoding="utf-8"))
    stem = f"{summary['model']}-{summary['dimension']}d"
    convergence(summary, args.output, stem)
    video(summary, args.study, args.output, stem, args.ffmpeg)


if __name__ == "__main__":
    main()
