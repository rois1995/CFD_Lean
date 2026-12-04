"""Generate the schema-v1 case inputs for the E1I-M driver controls."""

import json
from pathlib import Path
import sys


def burgers(limiter=None, *, integrator="fe", cells=9, reconstruction="muscl",
            grading=None, u="0.5 + sin(2*pi*x)", steps=2, cfl=0.03):
    scheme = {"reconstruction": reconstruction}
    if limiter is not None:
        scheme["limiter"] = limiter
    return {
        "schema_version": 1,
        "model": {"name": "burgers"},
        "mesh": {"cells": cells, "grading": grading or {"kind": "uniform"}},
        "initial_condition": {"sampling": {"kind": "center"}, "u": u},
        "scheme": scheme,
        "time": {"integrator": integrator, "policy": "fixed", "steps": steps,
                 "cfl": cfl, "cfl_max": 0.9},
        "output": {"snapshot_every": 4},
    }


def fixtures():
    for limiter in ("none", "minmod", "mc", "superbee", "vanleer", "vanalbada"):
        for integrator in ("fe", "ssprk2", "ssprk3"):
            yield f"sine-{limiter}-{integrator}.json", burgers(limiter, integrator=integrator)
    for limiter in ("vanleer", "vanalbada"):
        yield f"plateau-{limiter}.json", burgers(
            limiter, cells=6, u="if x < 5/6 then 0.3 else 0.7", steps=3, cfl=0.125)
    yield "scope-first-order.json", burgers(integrator="ssprk2", reconstruction="first-order")
    yield "scope-weno.json", burgers(reconstruction="weno-js5")
    yield "scope-widths.json", burgers("minmod", cells=8, grading={"kind": "widths", "values": [0.125] * 8})

    euler = burgers(reconstruction="first-order")
    euler["model"] = {"name": "euler", "gamma": 2}
    euler["initial_condition"] = {"sampling": {"kind": "center"}, "density": "1",
                                  "velocity": "1", "pressure": "1"}
    yield "scope-euler.json", euler
    yield "default-limiter.json", burgers(integrator="ssprk3")


if __name__ == "__main__":
    directory = Path(sys.argv[1])
    directory.mkdir(parents=True, exist_ok=True)
    for name, case in fixtures():
        (directory / name).write_text(json.dumps(case, indent=2) + "\n", encoding="utf-8")
