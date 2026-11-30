"""Read the documented CFD_Lean version-1 run format using the standard library."""
import csv
from dataclasses import dataclass
import json
import math
from pathlib import Path
import re


def read_csv(path):
    with path.open(newline="", encoding="utf-8") as stream:
        reader = csv.DictReader(stream)
        rows = list(reader)
    if not reader.fieldnames or len(set(reader.fieldnames)) != len(reader.fieldnames):
        raise ValueError(f"{path}: missing or duplicate columns")
    if not rows or any(None in row or None in row.values() for row in rows):
        raise ValueError(f"{path}: empty or malformed table")
    return rows


def finite(value):
    result = float(value)
    if not math.isfinite(result):
        raise ValueError(f"non-finite value {value!r}")
    return result


@dataclass(frozen=True)
class Snapshot:
    step: int
    time: float
    state: dict


class Run:
    def __init__(self, directory):
        self.path = Path(directory)
        self.manifest = json.loads((self.path / "run.json").read_text(encoding="utf-8"))
        if self.manifest["format_version"] != 1:
            raise ValueError("expected CFD_Lean run format version 1")
        self.dimension = self.manifest["mesh"]["dimension"]
        self.components = self.manifest["components"]
        raw_mesh = read_csv(self.path / "mesh.csv")
        self.mesh = {int(row["cell_id"]): row for row in raw_mesh}
        if len(self.mesh) != len(raw_mesh) or set(self.mesh) != set(range(self.manifest["mesh"]["cells"])):
            raise ValueError("mesh cell IDs do not match the manifest")
        if any(finite(row["measure"]) <= 0 for row in self.mesh.values()):
            raise ValueError("cell measures must be positive")
        self.paths = {}
        for path in (self.path / "snapshots").glob("solution_*.csv"):
            match = re.fullmatch(r"solution_([0-9]+)\.csv", path.name)
            if not match or int(match[1]) in self.paths:
                raise ValueError(f"invalid or repeated snapshot file {path}")
            self.paths[int(match[1])] = path
        if not {0, self.manifest["steps"]} <= self.paths.keys():
            raise ValueError("initial or final snapshot is missing")
        self.history = read_csv(self.path / "diagnostics.csv")
        if [int(row["step"]) for row in self.history] != list(range(self.manifest["steps"] + 1)):
            raise ValueError("diagnostics do not contain every step in order")
        self.times = [finite(row["time"]) for row in self.history]
        if (self.times[0] != self.manifest["initial_time"] or self.times[-1] != self.manifest["final_time"]
                or any(b < a for a, b in zip(self.times, self.times[1:]))
                or any(step >= len(self.times) for step in self.paths)):
            raise ValueError("inconsistent diagnostic times")

    def read_snapshot(self, path, step):
        time = self.times[step]
        states = {}
        for row in read_csv(path):
            cell = int(row["cell_id"])
            if cell in states or cell not in self.mesh or int(row["step"]) != step or finite(row["time"]) != time:
                raise ValueError(f"{path}: inconsistent snapshot step, time or cell ID")
            if any(finite(row[key]) != finite(self.mesh[cell][key]) for key in ("x", "y", "measure")):
                raise ValueError(f"{path}: geometry differs from mesh.csv")
            states[cell] = {col: finite(row[col]) for col in self.components}
        if states.keys() != self.mesh.keys():
            raise ValueError(f"{path}: missing cells")
        return Snapshot(step, time, states)

    def snapshot(self, step):
        return self.read_snapshot(self.paths[step], step)

    def at_time(self, time=None):
        step = self.manifest["steps"] if time is None else min(
            self.paths, key=lambda i: (abs(self.times[i] - finite(time)), i))
        return self.snapshot(step)

    def values(self, snapshot, variable):
        if variable in self.components:
            return {cell: q[variable] for cell, q in snapshot.state.items()}
        if self.manifest["model"] != "euler" or variable not in ("velocity", "y_velocity", "speed", "pressure"):
            raise ValueError(f"unknown variable {variable!r}")
        result = {}
        gamma = self.manifest["parameters"]["gamma"]
        for cell, q in snapshot.state.items():
            rho = q["density"]
            if rho <= 0:
                raise ValueError(f"cell {cell} has nonpositive density")
            vx, vy = q["x_momentum_density"] / rho, q.get("y_momentum_density", 0) / rho
            speed = math.hypot(vx, vy)
            p = (gamma - 1) * (q["total_energy_density"] - 0.5 * rho * speed**2)
            result[cell] = {"velocity": vx, "y_velocity": vy, "speed": speed, "pressure": p}[variable]
        return result

    def label(self):
        m = self.manifest
        limiter = "" if m["limiter"] is None else f"/{m['limiter']}"
        return f"{self.path.name} ({m['model']}, {m['reconstruction']}{limiter}, N={len(self.mesh)})"
