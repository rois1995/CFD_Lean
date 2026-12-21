"""Generate and inspect the supplementary, fixed graded 2D F9 contact."""

import argparse
import hashlib
import json
import math
from pathlib import Path

from check_f8_installed import conserved, word
from check_f9_installed import canonical, decoded
from f9_smooth_contact import GAMMA, SPEED, make_case
from f9_temporal_contact import read_run, weighted_l1


FACES = (0, 3/16, 6/16, 10/16, 13/16, 1)
SIZE = len(FACES) - 1
END_TIME = 1/8


def box(index):
    i, j = index % SIZE, index // SIZE
    return FACES[i], FACES[i+1], FACES[j], FACES[j+1]


def exact_density(index, time):
    lo, hi, bottom, top = box(index)
    wx = math.pi * (hi-lo)
    wy = math.pi * (top-bottom)
    amplitude = math.sin(wx)*math.sin(wy)/(8*wx*wy)
    phase = 2*math.pi*((lo+hi+bottom+top)/2 - 2*SPEED*time)
    return 1 + amplitude*math.sin(phase), -4*math.pi*SPEED*amplitude*math.cos(phase)


def graded_case(method, correction, denominator, spatial):
    case = make_case(2, SIZE, method, correction, 1/denominator)
    if not spatial:
        case["time"].update(integrator="ssprk3", steps=denominator//8)
    mesh = case["mesh"]
    for i, cell in enumerate(mesh["cells"]):
        lo, hi, bottom, top = box(i)
        cell["vertices"] = [[lo,bottom], [hi,bottom], [hi,top], [lo,top]]
        cell["volume"] = (hi-lo)*(top-bottom)
    for face in mesh["faces"]:
        lo, hi, bottom, top = box(face["owner"])
        face["area"] = ([top-bottom, 0] if face["neighbour"] == face["owner"]+1 else [0, hi-lo])
    for face in mesh["boundaries"]:
        lo, hi, bottom, top = box(face["owner"])
        mid_x, mid_y = (lo+hi)/2, (bottom+top)/2
        area, center = {
            "west": ([-(top-bottom), 0], [lo, mid_y]),
            "east": ([top-bottom, 0], [hi, mid_y]),
            "south": ([0, -(hi-lo)], [mid_x, bottom]),
            "north": ([0, hi-lo], [mid_x, top]),
        }[face["name"]]
        face.update(area=area, center=center)
    case["initial_condition"]["words"] = [
        list(map(word, conserved(exact_density(i, 0)[0], (SPEED, SPEED), 1, GAMMA)))
        for i in range(SIZE**2)
    ]
    return case


def case_stem(method, correction, denominator, spatial=False):
    return f"{correction}-{method}-{denominator}" + ("-spatial" if spatial else "")


def stage_cases(target):
    target.mkdir(parents=True, exist_ok=True)
    records = {}
    for method in ("muscl", "weno-js5"):
        for correction in ("epo", "blend"):
            for denominator in (256, 512, 1024, 2048):
                for spatial in (False, True):
                    stem = case_stem(method, correction, denominator, spatial)
                    data = canonical(graded_case(method, correction, denominator, spatial))+b"\n"
                    (target/f"{stem}.json").write_bytes(data)
                    records[stem] = hashlib.sha256(data).hexdigest()
    manifest = {"schema": 1, "faces": list(map(word, FACES)), "case_sha256": records}
    (target/"cases.json").write_bytes(canonical(manifest)+b"\n")


def check_geometry(run):
    volumes = list(map(decoded, run["mesh"]["volumes"]))
    for index, volume in enumerate(volumes):
        lo, hi, bottom, top = box(index)
        assert volume == (hi-lo)*(top-bottom)
        actual = run["mesh"]["vertices"][index]
        assert [list(map(decoded, vertex)) for vertex in actual] == [
            [lo,bottom], [hi,bottom], [hi,top], [lo,top]]
    assert len(volumes) == SIZE**2
    return volumes


def spatial_error(run, volume):
    visit, = run["steps"][0]["stages"]
    assert visit["label"] == 0 and decoded(visit["time_word"]) == 0
    values = [0.0]*SIZE**2
    for face in visit["interior"]:
        mass = decoded(face["transfer_words"][0])
        values[face["owner"]["cell"]] += mass
        values[face["neighbor"]] -= mass
    for face in visit["boundary"]:
        values[face["owner"]["cell"]] += decoded(face["transfer_words"][0])
    residual = [-f/v for f, v in zip(values, volume, strict=True)]
    reference = [exact_density(i, 0)[1] for i in range(SIZE**2)]
    return weighted_l1(residual, reference, volume)


def summarize(target, method, correction, denominator):
    exact_final = [exact_density(i, END_TIME)[0] for i in range(SIZE**2)]
    stem = case_stem(method, correction, denominator, spatial=True)
    spatial_case = target/f"{stem}.json"
    trace = json.loads((target/stem/"f9-trace.json").read_bytes())
    baseline = trace["run"]
    assert trace["kind"] == "f9-stage-v1" and trace["schema_version"] == 1
    assert trace["trace_sha256"] == hashlib.sha256(canonical(baseline)).hexdigest()
    assert baseline["case_sha256"] == hashlib.sha256(spatial_case.read_bytes()).hexdigest()
    assert baseline["integrator"] == "forward-euler" and baseline["reconstruction"] == method
    assert baseline["correction"] == correction and len(baseline["steps"]) == 1
    volumes = check_geometry(baseline)
    scale = END_TIME*spatial_error(baseline, volumes)
    rows = []
    previous = None
    for d in (denominator, 2*denominator, 4*denominator):
        stem = case_stem(method, correction, d)
        path = target/stem/"f9-trace.json"
        if not path.is_file():
            break
        run, dt = read_run(target/f"{stem}.json", path)
        assert dt == 1/d and run["mesh_sha256"] == baseline["mesh_sha256"]
        assert run["executable_sha256"] == baseline["executable_sha256"]
        assert run["initial_words"] == baseline["initial_words"]
        values = [decoded(row[0]) for row in run["final_words"]]
        row = {"dt": dt, "steps": len(run["steps"]), "l1_error": weighted_l1(values, exact_final, volumes)}
        if previous is not None:
            row["l1_pair_difference"] = weighted_l1(values, previous, volumes)
            row["below_spatial_tenth"] = row["l1_pair_difference"] < scale/10
        rows.append(row)
        previous = values
    return {"method": method, "correction": correction, "scaled_initial_residual_error": scale,
            "rows": rows, "obligation": "supplementary", "time": END_TIME}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Path)
    parser.add_argument("--summarize", nargs=3, metavar=("METHOD", "CORRECTION", "DENOMINATOR"))
    args = parser.parse_args()
    if args.summarize:
        method, correction, denominator = args.summarize
        print(json.dumps(summarize(args.target, method, correction, int(denominator)), sort_keys=True))
    else:
        stage_cases(args.target)
