"""Generate and inspect the frozen F9 smooth moving-contact spatial controls."""

import argparse
import hashlib
import json
import math
from pathlib import Path

from check_f8_installed import conserved, fields, indexed_mesh, line_mesh, patch, word
from check_f9_installed import TOL, decoded

SIZES = (16, 32, 64, 128)
SPEED = 1 / 4
GAMMA = 3 / 2


def cell_coordinates(dimension, size, index):
    cell = (index,) if dimension == 1 else (index % size, index // size)
    return cell, tuple((i + 1 / 2) / size for i in cell)


def analytic_density(dimension, size, index, time):
    _, coordinates = cell_coordinates(dimension, size, index)
    phase = math.tau * (sum(coordinates) - dimension * SPEED * time)
    xi = math.pi / size
    amplitude = (math.sin(xi) / xi) ** dimension / 8
    return 1 + amplitude * math.sin(phase), -math.tau * dimension * SPEED * amplitude * math.cos(phase)


def make_case(dimension, size, order, correction, dt):
    if dt <= 0 or math.frexp(dt)[0] != 1 / 2:
        raise ValueError("the trial step must be a positive power of two")
    scheme = {"reconstruction": {"first-order": "first-order", "muscl": "muscl", "weno-js5": "weno-js5"}[order]}
    if order == "muscl":
        scheme["limiter"] = "vanleer"
    if correction:
        if order == "first-order":
            raise ValueError("a correction requires reconstructed states")
        scheme["correction"] = correction
    labels = ["west", "east"] if dimension == 1 else ["west", "east", "south", "north"]
    domain = ("0", "1")
    mesh = (line_mesh({"domain": domain, "cells": size}) if dimension == 1 else
            indexed_mesh((size, size), (domain, domain)))
    velocity = (SPEED,) * dimension
    phase = "x-t/4" if dimension == 1 else "x+y-t/2"
    rho = f"1+sin(2*pi*({phase}))/8"
    words = []
    for i in range(size ** dimension):
        density, _ = analytic_density(dimension, size, i, 0)
        words.append([word(value) for value in conserved(density, velocity, 1, GAMMA)])
    return {"schema_version": dimension, "model": {"name": "euler", "gamma": GAMMA},
            "mesh": mesh, "initial_condition": {"words": words}, "scheme": scheme,
            "boundary_condition": {"kind": "euler-physical-v2", "patches": [
                patch(label, "far-field", fields(rho, 1, velocity)) for label in labels]},
            "time": {"policy": "fixed", "integrator": "fe", "dt": dt, "steps": 1, "cfl_max": 1 / 8},
            "evidence": {"kind": "f9-stage-v1"}}


def first_visit(case_file, report):
    case_bytes = case_file.read_bytes()
    source = json.loads(case_bytes)
    trace = json.loads(report.read_bytes())
    run = trace["run"]
    assert run["case_sha256"] == hashlib.sha256(case_bytes).hexdigest()
    assert run["reconstruction"] == source["scheme"]["reconstruction"]
    assert run["correction"] == source["scheme"].get("correction", "none")
    assert trace["kind"] == source["evidence"]["kind"] and trace["schema_version"] == 1
    stage = run["steps"][0]["stages"][0]
    assert stage["label"] == 0 and decoded(stage["time_word"]) == 0
    return run, stage


def spatial_row(dimension, size, candidate, first_order, *, jacobian=1, time_scale=1):
    run, stage = candidate
    base_run, base_stage = first_order
    if run["mesh_sha256"] != base_run["mesh_sha256"] or stage["input_words"] != base_stage["input_words"]:
        raise ValueError("the candidate and first order must read identical mesh and initial state")
    volume = [decoded(w) for w in run["mesh"]["volumes"]]
    if volume != [jacobian * size ** (-dimension)] * (size ** dimension):
        raise ValueError("invalid uniform refinement geometry")
    residual = [0.0] * len(volume)
    active = 0
    for face, old in zip(stage["interior"], base_stage["interior"], strict=True):
        assert face["owner"]["cell"] == old["owner"]["cell"] and face["neighbor"] == old["neighbor"]
        q = [decoded(w) for w in face["transfer_words"]]
        low = [decoded(w) for w in old["transfer_words"]]
        active += any(abs(x - y) > TOL * max(1, abs(x), abs(y)) for x, y in zip(q, low, strict=True))
        residual[face["owner"]["cell"]] += q[0]
        residual[face["neighbor"]] -= q[0]
    for face in stage["boundary"]:
        residual[face["owner"]["cell"]] += decoded(face["transfer_words"][0])
    error = {"interior": [], "boundary": []}
    for i, flux in enumerate(residual):
        _, expected = analytic_density(dimension, size, i, 0)
        cell, _ = cell_coordinates(dimension, size, i)
        region = "boundary" if any(k < 2 or k >= size - 2 for k in cell) else "interior"
        error[region].append(abs(-flux / volume[i] - expected / time_scale))
    return {"size": size, "interior": math.fsum(error["interior"]) / len(error["interior"]),
            "boundary": math.fsum(error["boundary"]) / len(error["boundary"]),
            "active_fraction": active / len(stage["interior"])}


def resolved_slopes(rows, reconstruction):
    if tuple(row["size"] for row in rows) != SIZES:
        raise ValueError("the frozen study requires all four refinements")
    slopes = {}
    floors = {"muscl": (1.75, 1.5), "weno-js5": (3.5, 3.0)}[reconstruction]
    for region, threshold in zip(("interior", "boundary"), floors, strict=True):
        a, b, c = [row[region] for row in rows[-3:]]
        resolved = a > b > c > 2 ** -40
        slope = (math.log2(a) - math.log2(c)) / 2 if resolved else None
        slopes[region] = {"slope": slope, "threshold": threshold, "met": resolved and slope >= threshold}
    slopes["active_met"] = rows[-1]["active_fraction"] > 0.9
    return slopes


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dimension", type=int, choices=(1, 2))
    parser.add_argument("size", type=int, choices=SIZES)
    parser.add_argument("reconstruction", choices=("first-order", "muscl", "weno-js5"))
    parser.add_argument("--correction", choices=("epo", "blend", "check"))
    parser.add_argument("--dt", type=float, required=True)
    parser.add_argument("--spatial", action="store_true")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.spatial and args.dimension != 2:
        parser.error("--spatial requires dimension 2")
    case = make_case(args.dimension, args.size, args.reconstruction, args.correction, args.dt)
    if args.spatial:
        case["evidence"]["kind"] = "f9-spatial-v1"
    args.output.write_text(json.dumps(case) + "\n")
