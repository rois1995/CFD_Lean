"""Independently audit the saved F6 Euler moving-shock comparison data."""

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import struct
import sys

from f6_historical_baselines import digest, read_json, require


def rational_word(word):
    bits = int(word)
    require(str(bits) == word, f"non-canonical binary64 word: {word!r}")
    return Fraction(struct.unpack(">d", bits.to_bytes(8, "big"))[0])


def canonical_sha256(record):
    encoded = json.dumps(record, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(encoded.encode()).hexdigest()


def payloads(directory, checkpoint):
    previous = canonical_sha256(checkpoint)
    records = []
    for index in range(2):
        segment = read_json(directory / f"segment-{index}.json")
        payload = segment["payload"]
        start = 4 * index
        require(payload["start"] == start and payload["end"] == start + 4, "wrong segment bounds")
        require(payload["predecessor_sha256"] == previous, "wrong predecessor")
        require(Fraction(payload["exact_start"]) == Fraction(start, 1024), "wrong segment start clock")
        require(Fraction(payload["exact_end"]) == Fraction(start + 4, 1024), "wrong segment end clock")
        previous = canonical_sha256(payload)
        require(segment["sha256"] == previous, "wrong segment digest")
        records.extend(payload["steps"])
    return records


def pressure(state, gamma):
    density, momentum, energy = state
    return (gamma - 1) * (energy - momentum**2 / (2 * density))


def audit(case, solver, resumed, uninterrupted):
    checkpoint = read_json(resumed / "checkpoint.json")
    require(checkpoint == read_json(uninterrupted / "checkpoint.json"), "genesis differs on resume")
    require(checkpoint["case_sha256"] == digest(case), "case identity differs")
    require(checkpoint["executable_sha256"] == digest(solver), "solver identity differs")
    native = checkpoint["native"]
    require((native["driver"], native["model"], native["flux"], native["reconstruction"])
            == ("fv1d", "euler", "rusanov", "first-order"), "wrong native dispatch")
    gamma = rational_word(native["gamma_word"])
    require(gamma == Fraction(1.4), "wrong native gamma")
    shock = native["pde_benchmark"]
    require(shock["reference_id"] == "euler1d-moving-shock-v1", "unknown profile")
    require(shock["source_sha256"] ==
            "ec7abcd64c2322ce854db17e6bb69c8d2fe0977afe234f07555fd23469c4f19f", "wrong reference package")
    require((shock["pde_error_status"], shock["boundary_validity"]) == ("not_computed", "pending"),
            "unexpected PDE status")
    require(shock["native_exterior"] ==
            {"rule": "periodic-wrap", "paired_faces": [0, 64], "prescribed_exterior_states": None},
            "wrong native exterior information")
    reference = shock["reference_exterior"]
    left = (Fraction(1), Fraction(3), Fraction(44, 7))
    right = (Fraction(8, 3), Fraction(14, 3), Fraction(509, 42))
    require(tuple(map(Fraction, reference["left_state"])) == left and
            tuple(map(Fraction, reference["right_state"])) == right, "wrong reference plateaus")
    require(reference["rule"] == "constant-plateaus-of-unbounded-profile" and
            reference["component_order"] == ["density", "momentum", "energy"], "wrong reference interpretation")
    require(Fraction(shock["reference_gamma"]) == Fraction(7, 5) and
            Fraction(shock["reference_shock_speed"]) == 1 and
            Fraction(shock["reference_initial_shock_position"]) == 0, "wrong reference parameters")

    faces = tuple(map(rational_word, shock["unit_face_words"]))
    require(faces == tuple(Fraction(i, 64) for i in range(65)), "wrong native face words")
    widths = tuple(map(rational_word, native["width_words"]))
    require(tuple(b - a for a, b in zip(faces[:-1], faces[1:], strict=True)) == widths,
            "face words and cell width words disagree")
    scale = Fraction(shock["physical_coordinate_scale"])
    offset = Fraction(shock["physical_coordinate_offset"])
    first, last = shock["window_face_indices"]
    require((first, last, scale, offset) == (30, 34, 32, -16), "wrong spatial comparison scope")
    physical_faces = tuple(scale * x + offset for x in faces)
    require((physical_faces[first], physical_faces[last]) == (-1, 1) and
            tuple(map(Fraction, shock["window_physical_faces"])) == (-1, 1), "wrong physical window")

    genesis = checkpoint["initial"]
    require(len(genesis) == 64, "wrong genesis shape")
    expected = []
    for density, velocity, gas_pressure in ((1.0, 3.0, 5 / 7), (8 / 3, 7 / 4, 45 / 14)):
        expected.extend([(density, density * velocity, gas_pressure / (float(gamma) - 1) +
                          0.5 * density * velocity * velocity)] * 32)
    require([tuple(map(rational_word, state)) for state in genesis] == expected, "wrong native initial samples")
    records = payloads(resumed, checkpoint)
    require(records == payloads(uninterrupted, checkpoint), "resumed stage words differ")
    require(len(records) == 8, "wrong prefix count")
    reach = 3 * len(records)
    require(shock["provisional_dependency_cells"] == [first - reach, last - 1 + reach] == [6, 57],
            "wrong provisional dependency index range")

    floor = Fraction(1, 2**24)
    biggest_cfl = Fraction(0)
    density_min = None
    pressure_min = None
    clock = Fraction(0)
    prior = genesis
    for step, row in enumerate(records, 1):
        dt = rational_word(row["dt_word"])
        require(row["number"] == step and dt == Fraction(1, 1024), "wrong ordered timestep")
        require(len(row["slots"]) == 6 and all(len(slot) == 64 for slot in row["slots"]), "wrong slot shape")
        require(row["slots"][0] == row["input"] == prior, "wrong incoming state")
        require(row["slots"][-1] == row["output"], "wrong outgoing state")
        visits = [(v["visit"], v["input_slot"], v["output_slot"], Fraction(v["exact_input_time"]))
                  for v in row["fe_visits"]]
        require(visits == [(1, 0, 1, clock), (2, 1, 2, clock + dt), (3, 3, 4, clock + dt/2)],
                "wrong SSPRK3 visit order or input clocks")
        clock += dt
        require(rational_word(row["time_word"]) == clock, "wrong native clock")
        biggest_cfl = max(biggest_cfl, *(rational_word(v["native_cfl_word"]) for v in row["fe_visits"]))
        for slot in row["slots"]:
            for cell in slot:
                state = tuple(map(rational_word, cell))
                density = state[0]
                gas_pressure = pressure(state, gamma)
                require(density > floor and gas_pressure > floor, "native state outside reported margins")
                density_min = density if density_min is None else min(density_min, density)
                pressure_min = gas_pressure if pressure_min is None else min(gas_pressure, pressure_min)
        prior = row["output"]
    require(prior != genesis and biggest_cfl <= Fraction(1, 2), "trivial or CFL-invalid trajectory")
    for frame in genesis, prior:
        densities = [rational_word(cell[0]) for cell in frame]
        require(max(densities) - min(densities) > Fraction(1, 2**12), "constant density frame")
    time_scale = Fraction(shock["physical_time_scale"])
    time_offset = Fraction(shock["physical_time_offset"])
    require((time_scale, time_offset) == (32, 0), "wrong physical clock map")
    physical_time = time_scale * clock + time_offset
    require(physical_faces[32] < physical_time < physical_faces[33] and physical_time == Fraction(1, 4),
            "wrong terminal shock position")
    return {"steps": len(records), "unit_time": str(clock), "physical_time": str(physical_time),
            "native_maximum_cfl": str(biggest_cfl), "minimum_density": str(density_min),
            "minimum_pressure": str(pressure_min), "geometry_and_stage_words_match": True}


def mutate_window(source, target):
    target.mkdir()
    checkpoint = read_json(source / "checkpoint.json")
    checkpoint["native"]["pde_benchmark"]["window_face_indices"][0] = 31
    (target / "checkpoint.json").write_text(json.dumps(checkpoint))
    previous = canonical_sha256(checkpoint)
    manifest = read_json(source / "manifest.json")
    manifest["payload"]["checkpoint_sha256"] = previous
    for index in range(2):
        name = f"segment-{index}.json"
        segment = read_json(source / name)
        segment["payload"]["predecessor_sha256"] = previous
        previous = canonical_sha256(segment["payload"])
        segment["sha256"] = previous
        manifest["payload"]["segments"][index]["sha256"] = previous
        (target / name).write_text(json.dumps(segment))
    manifest["sha256"] = canonical_sha256(manifest["payload"])
    (target / "manifest.json").write_text(json.dumps(manifest))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", required=True, type=Path)
    parser.add_argument("--solver", required=True, type=Path)
    parser.add_argument("--resumed", required=True, type=Path)
    parser.add_argument("--uninterrupted", required=True, type=Path)
    parser.add_argument("--mutated", type=Path)
    args = parser.parse_args()
    try:
        report = audit(args.case, args.solver, args.resumed, args.uninterrupted)
        if args.mutated is not None:
            mutate_window(args.resumed, args.mutated)
        print(json.dumps(report, sort_keys=True))
    except (OSError, ValueError, KeyError) as error:
        print(f"shock trace mismatch: {error}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
