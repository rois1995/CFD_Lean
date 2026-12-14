"""Compare complete native periodic 2D stage observations across the C3 archive."""

import argparse
from itertools import product
import json
from pathlib import Path


CASES = (
    "advection2d-sine-cosine",
    "advection2d-sine-cosine-sheared",
    "burgers2d-sine",
    "burgers2d-sine-sheared",
)
MODES = ("first", "unlimited", "BJ")
STAGE_COUNTS = {"FE": 1, "SSPRK2": 2, "SSPRK3": 3}
EXPECTED = set(product(CASES, MODES, STAGE_COUNTS))


def is_word(value):
    return type(value) is int and 0 <= value < 2**64


def valid_state(values):
    return isinstance(values, list) and len(values) == 64 and all(map(is_word, values))


def indexed(path):
    raw = json.loads(path.read_bytes())
    if not isinstance(raw, list):
        raise ValueError(f"{path}: expected an array of observations")
    rows = {}
    for row in raw:
        if set(row) != {"case", "spatial", "temporal", "timestep_word", "output_words", "stages"}:
            raise ValueError(f"{path}: unexpected observation fields")
        key = (row["case"], row["spatial"], row["temporal"])
        if key not in EXPECTED or key in rows:
            raise ValueError(f"{path}: unexpected or repeated observation {key}")
        if not is_word(row["timestep_word"]) or not valid_state(row["output_words"]):
            raise ValueError(f"{path}: invalid output or timestep words for {key}")
        stages = row["stages"]
        if (len(stages) != STAGE_COUNTS[key[2]]
                or any(type(stage["stage"]) is not int or stage["stage"] != ordinal
                       for ordinal, stage in enumerate(stages, 1))):
            raise ValueError(f"{path}: incomplete or misordered FE observations for {key}")
        for stage in stages:
            radius = stage["radius"]
            if (set(stage) != {"stage", "state_words", "radius"}
                    or not valid_state(stage["state_words"])
                    or set(radius) != {"speed_word", "owner"}
                    or not is_word(radius["speed_word"])
                    or type(radius["owner"]) is not int or not 0 <= radius["owner"] < 64):
                raise ValueError(f"{path}: invalid FE observation for {key}, stage {stage['stage']}")
        rows[key] = row
    if rows.keys() != EXPECTED:
        raise ValueError(f"{path}: missing observations {sorted(EXPECTED - rows.keys())}")
    return rows


def compare(archive, candidate):
    old = indexed(archive)
    live = indexed(candidate)
    for key in old:
        if old[key] != live[key]:
            changed = sorted(name for name in old[key].keys() | live[key].keys()
                             if old[key].get(name) != live[key].get(name))
            raise ValueError(f"Native periodic replay differs for {key}: {', '.join(changed)}")
    print(f"Native periodic stage replay: {len(old)} bitwise matches")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    compare(args.archive, args.candidate)
