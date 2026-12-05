"""Reproduce the frozen E1W-B fixture words and compare the compiled exact prefixes."""

import argparse
import json
from fractions import Fraction as Q
from math import inf, nextafter
from pathlib import Path
import struct

from e1w_b_burgers_oracle import BUDGET, certify, trace, words


def floats(fixture):
    def decode(word):
        return struct.unpack(">d", bytes.fromhex(word))[0]
    return (decode(fixture["dx_word"]), decode(fixture["dt_word"]),
            [decode(w) for w in fixture["initial_words"]])


def record_words(records):
    return [tuple(int(w, 16) for w in words([dt, *(u for stage in stages for u in stage)]))
            for dt, stages in records]


def compare(log, fixtures):
    prefixes = {}
    gates = {}
    observed = {}
    controls_passed = False
    with log.open() as stream:
        for line in stream:
            parts = line.split()
            if parts and parts[0] == "prefix":
                _, case, *row = parts
                prefixes.setdefault(case, []).append(tuple(map(Q, row)))
            if parts and parts[0] == "record":
                _, case, *row = parts
                observed.setdefault(case, []).append(tuple(map(int, row)))
            if parts and parts[0] == "gate":
                _, case, *row = parts
                assert case not in gates
                gates[case] = row
                print(line, end="")
            controls_passed |= line.strip() == "exact controls passed"
    assert set(gates) == {"sine-fe", "sine-ssprk3", "square-fe", "square-ssprk3", "rough-fe",
                          "cfl-cap-fe"}
    assert gates["rough-fe"][:4] == ["rejected", "contraction-guard", "1", "0"]
    assert gates["cfl-cap-fe"][:4] == ["rejected", "cfl-cap", "1", "0"]
    assert not ({"rough-fe", "cfl-cap-fe"} & prefixes.keys())
    for case, (dx, dt, initial) in fixtures.items():
        if case == "rough":
            assert observed.pop("rough-fe") == record_words(trace("fe", dx, initial, [dt]))
            continue
        if case == "square":
            assert observed.pop("cfl-cap-fe") == record_words(
                trace("fe", dx, initial, [nextafter(dt, inf)]))
        for method in ("fe", "ssprk3"):
            label = f"{case}-{method}"
            records = trace(method, dx, initial, [dt] * 1000)
            assert observed.pop(label) == record_words(records)
            expected = [(r, r/Q(dx), d)
                        for r, d in certify(method, dx, initial, records, 1000, BUDGET)]
            assert prefixes[label] == expected
            assert gates[label][:2] == ["accepted", "1000"]
            assert tuple(map(Q, gates[label][2:4])) == expected[-1][:2]
    for method in ("fe", "ssprk3"):
        for label, dx, ts, initial in (
            ("short", 3., [0.25, 0.125], [1., 2., 0.]),
            ("mixed", 1., [0.5, 0.25], [1., 1., -1., -1.]),
        ):
            records = trace(method, dx, initial, ts)
            assert observed.pop(f"{label}-{method}") == record_words(records)
            assert prefixes[f"{label}-{method}"] == [
                (r, r/Q(dx), d) for r, d in certify(method, dx, initial, records, 2, BUDGET)]
    assert not observed and controls_passed
    print("The 4,000 gate prefixes, short exact traces and native words match the frozen oracle.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-words", type=Path)
    parser.add_argument("--compare", type=Path)
    args = parser.parse_args()
    gate = json.loads(Path("specifications/E1W-B-results.json").read_text())["gate"]
    fixtures = {name: gate["fixtures"][name] for name in ("sine", "square")}
    if args.write_words:
        args.write_words.write_text("".join(
            " ".join((name, *(str(int(w, 16)) for w in
                             (f["dx_word"], f["dt_word"], *f["initial_words"])))) + "\n"
            for name, f in {**fixtures, "rough": gate["negative_control"]}.items()))
    if args.compare:
        compare(args.compare, {name: floats(f) for name, f in
                               {**fixtures, "rough": gate["negative_control"]}.items()})
