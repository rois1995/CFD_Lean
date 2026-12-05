"""Exact controls for the proposed fixed-grid Euler shadow certificate."""

import argparse
import json
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from math import ceil, isfinite
from pathlib import Path
from struct import unpack

import e1w_euler_basis_oracle as study
from e1w_study_oracle import Rejected, e1e, words

MAP = Path(__file__).resolve().parents[2] / "specifications/E1W-E-results.json"


@cache
def grid_at(bits):
    class Grid(study.Interval):
        __slots__ = ()
        cap = 1 << (1024 + bits)

        def __init__(self, lo, hi):
            if max(abs(lo), abs(hi)) > self.cap:
                raise Rejected("endpoint-limit")
            super().__init__(lo, hi)

        def sqrt(self):
            out = super().sqrt()
            if not (0 <= out.lo <= out.hi
                    and out.lo**2 <= self.lo * self.grid <= self.hi * self.grid <= out.hi**2):
                raise Rejected("invalid-parameters")
            return out

    Grid.bits, Grid.grid = bits, 1 << bits
    Grid.zero, Grid.one, Grid.half, Grid.two = map(Grid.point, (0, 1, Q(1, 2), 2))
    return Grid


def restart(method, dx, gamma, bits):
    grid = grid_at(bits)
    point, scale = grid.point, grid.grid
    gx, gg = map(point, (dx, gamma))
    gm1 = gg - grid.one
    radius, previous = Q(0), None

    def advance(dt, shadow):
        nonlocal radius, previous
        gt = point(dt)
        ratio = gt / gx
        initial = [tuple(map(point, cell)) for cell in shadow]
        bases = [study.characteristic(cell, gm1, gg) for cell in initial]
        columns = [basis for basis, _ in bases]
        row_norms = [tuple(sum(x.mag() for x in row) for row in zip(*basis))
                     for basis in columns]
        change = scale
        if previous is not None:
            change = max(scale, *(study.norm(zip(*(study.matvec(inv, col) for col in old)))
                                  for old, (_, inv) in zip(previous, bases, strict=True)))
        start = ceil(change * radius)

        def stage(center, spread):
            tube = []
            for cell, row in zip(center, row_norms, strict=True):
                widths = (study.ceil_div(v * spread, scale) for v in row)
                tube.append(tuple(grid(x.lo - w, x.hi + w) for x, w in zip(cell, widths, strict=True)))
            factor = Q(study.stage_factor(tube, bases, ratio, gm1, gg), scale)
            value = e1e.euler(gx, gt, center, gg, point, grid.sqrt, study.audit, grid.max_hull)
            return value, factor

        local, factor = stage(initial, start)
        if method == "ssprk3":
            second, l2 = stage(local, ceil(factor * start))
            third = e1e.blend(point(Q(3, 4)), initial, point(Q(1, 4)), second)
            third_factor = Q(3, 4) + factor * l2 / 4
            last, l3 = stage(third, ceil(third_factor * start))
            local = e1e.blend(point(Q(1, 3)), initial, point(Q(2, 3)), last)
            factor = Q(1, 3) + Q(2, 3) * l3 * third_factor

        center = [tuple(grid((x.lo + x.hi) // 2, (x.lo + x.hi) // 2) for x in cell)
                  for cell in local]
        defect = max(z.mag() for cell, mid, (_, inv) in zip(local, center, bases, strict=True)
                     for z in study.matvec(inv, tuple(x - y for x, y in zip(cell, mid, strict=True))))
        radius = Q(ceil(factor * change * radius) + defect, scale)
        previous = columns
        new_shadow = [tuple(Q(x.lo, scale) for x in cell) for cell in center]
        shadow_bounds = [tuple(Q(v, scale) * radius for v in row) for row in row_norms]
        return new_shadow, shadow_bounds

    return advance


def ensure(condition, reason, k):
    if not condition:
        raise Rejected(reason, k)


def certify(method, dx, gamma, cfl, cfl_max, bits, count, initial, trace):
    """Return accepted component bounds in cell order, or the first rejected prefix."""
    n = len(initial)
    ensure(all(len(u) == 3 for u in initial), "shape", 0)
    ensure(3 <= n <= 1024, "resource-limit", 0)
    ensure(all(map(isfinite, (dx, gamma, cfl, cfl_max))), "nonfinite", 0)
    ensure(dx >= e1e.MARGIN and gamma > 1 and 0 < cfl <= cfl_max, "invalid-parameters", 0)
    ensure(len(trace) == count, "shape", 0)
    ensure(64 <= bits <= 512 and 1 <= count <= 2048 and 3*n*count <= 262144,
           "resource-limit", 0)
    ensure(all(map(isfinite, e1e.flatten(initial))), "nonfinite", 0)

    old = initial
    shadow = [tuple(map(Q, cell)) for cell in initial]
    reports = [[(Q(0),) * 3 for _ in initial]]
    advance = restart(method, dx, gamma, bits)
    for k, (dt, output) in enumerate(trace, 1):
        ensure(isfinite(dt), "nonfinite", k)
        ensure(dt >= 0, "invalid-parameters", k)
        ensure(len(output) == n and all(len(u) == 3 for u in output), "shape", k)
        ensure(all(map(isfinite, e1e.flatten(output))), "nonfinite", k)
        try:
            study.check_words(method, dx, dt, old, output, gamma)
        except (ArithmeticError, Rejected) as exc:
            # E1E's Python replay raises for undefined native primitives.
            raise Rejected("word-binding", k) from exc
        try:
            shadow, shadow_bounds = advance(dt, shadow)
        except Rejected as exc:
            raise Rejected(exc.args[0], k) from exc
        bounds = [tuple(abs(Q(w) - s) + r for w, s, r in zip(cell, mid, err, strict=True))
                  for cell, mid, err in zip(output, shadow, shadow_bounds, strict=True)]
        ensure(max(e1e.flatten(bounds)) <= e1e.ERROR_BUDGET, "error-budget", k)
        reports.append(bounds)
        old = output
    return reports


def decode(word):
    return unpack(">d", bytes.fromhex(word))[0]


def gate(row, fixtures, count):
    fixture = fixtures[row["fixture"]]
    dx, gamma, cfl, cfl_max, dt = (decode(fixture[key]) for key in
                                  ("dx_word", "gamma_word", "cfl_word", "cfl_max_word", "dt_word"))
    initial = [tuple(map(decode, cell)) for cell in fixture["initial_words"]]
    method = row["method"]
    steps = [dt] * count
    outputs = e1e.native_trace(method, dx, steps, initial, gamma)
    trace_hash = sha256()
    for timestep, output in zip(steps, outputs, strict=True):
        trace_hash.update(bytes.fromhex("".join(words([timestep, *e1e.flatten(output)]))))
    assert trace_hash.hexdigest() == row["native_trace_sha256"]
    limits = (method, dx, gamma, cfl, cfl_max, row["bits"], count, initial, list(zip(steps, outputs)))
    try:
        reports = certify(*limits)
    except Rejected as exc:
        assert row["expected"] == "reject" and exc.args == (row["reason"], row["prefix"])
        return {"outcome": "reject", "reason": exc.args[0], "prefix": exc.args[1]}
    assert row["expected"] == "accept"
    peak = max(value for report in reports for value in e1e.flatten(report))
    return {"outcome": "accept", "accepted_steps": len(reports) - 1, "peak_bound": str(peak)}


def check():
    assert words([1., 2., .5, .75, .25, 1./3, 2./3]) == (
        "3ff0000000000000", "4000000000000000", "3fe0000000000000",
        "3fe8000000000000", "3fd0000000000000", "3fd5555555555555", "3fe5555555555555",
    )
    grid = grid_at(64)
    root = grid.point(2).sqrt()
    assert root.hi == root.lo + 1 and root.lo**2 < 2 * grid.grid**2 < root.hi**2
    e1e.expected_failure(("invalid-parameters",), lambda: grid.point(-1).sqrt())
    e1e.expected_failure(("endpoint-limit",), lambda: grid.point((1 << 1024) + 1))

    dx, gamma, dt = 1., 2., .25
    initial = [(1., 0., .5), (4., 0., .5)] * 2
    for method in e1e.METHODS:
        def replay(initial, trace, bits=96):
            return certify(method, dx, gamma, .5, .5, bits, len(trace), initial, trace)

        output = e1e.machine_step(method, dx, dt, initial, gamma)
        bounds = replay(initial, [(dt, output)])[1]
        if method == "fe":
            assert output == [(1.75, 0., .5), (3.25, 0., .5)] * 2
            assert bounds == [(Q(0),) * 3] * 4
        independent = e1e.interval_step(
            method, dx, dt, [tuple(map(e1e.singleton, u)) for u in initial], gamma)
        for enclosure, w, bound in zip(
                e1e.flatten(independent), e1e.flatten(output), e1e.flatten(bounds), strict=True):
            assert max(Q(0), enclosure.lo - Q(w), Q(w) - enclosure.hi) <= bound
        constant = [initial[0]] * 4
        same = e1e.machine_step(method, dx, 0., constant, gamma)
        assert max(e1e.flatten(replay(constant, [(0., same)])[1])) <= Q(1, 1 << 90)

        damaged = [(-0., 0., .5), *output[1:]]
        e1e.expected_failure(("word-binding", 1), lambda: replay(initial, [(dt, damaged)]))
        e1e.expected_failure(("nonfinite", 1), lambda: replay(initial, [(float("nan"), [])]))
        e1e.expected_failure(("invalid-parameters", 1), lambda: replay(initial, [(-dt, [])]))
        e1e.expected_failure(("shape", 1), lambda: replay(initial, [(dt, [])]))
        e1e.expected_failure(("resource-limit", 0), lambda: replay(initial, [(dt, output)], 513))
        small = [(2.**-25, 0., .5)] * 4
        same_small = e1e.machine_step(method, dx, dt, small, gamma)
        e1e.expected_failure(("invalid-parameters", 1), lambda: replay(small, [(dt, same_small)]))
        mixed = [(1., -0., .5), (1., 0., .5)] * 2
        zero = e1e.machine_step(method, dx, 0., mixed, gamma)
        rho, mom, energy = zero[0]
        bad_zero = [(rho, -mom, energy), *zero[1:]]
        e1e.expected_failure(("word-binding", 1), lambda: replay(mixed, [(0., bad_zero)]))
    print("Exact interval, tie, FE step, word, failure-order and resource controls passed.")


def check_pins(config):
    base = MAP.parent.parent
    pins = {
        config["scope"]: config["scope_sha256"],
        config["proposal_oracle"]: config["proposal_oracle_sha256"],
        **config["dependency_sha256"],
        **config["oracle_dependency_sha256"],
    }
    for path, digest in pins.items():
        assert sha256((base / path).read_bytes()).hexdigest() == digest, path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("check", "gate"))
    parser.add_argument("row", nargs="?")
    args = parser.parse_args()
    config = json.loads(MAP.read_text())
    if args.command == "check":
        check_pins(config)
        check()
    else:
        config = config["gate"]
        selected = [row for row in config["rows"] if args.row in (None, row["id"])]
        if not selected:
            parser.error("unknown gate row")
        for row in selected:
            print(json.dumps({"id": row["id"], **gate(row, config["fixtures"], config["steps"])}),
                  flush=True)


if __name__ == "__main__":
    main()
