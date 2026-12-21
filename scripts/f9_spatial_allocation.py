"""Check the frozen F9 allocation rule using 32² and 64² native receipts."""

import argparse
import json
import re
from pathlib import Path


METHODS = ("first-order", "muscl", "weno-js5")
OPERATIONS = ("capture", "replay")
LIMITS = {"wall_seconds": 3600, "max_rss_kib": 8 * 1024**2, "cgroup_bytes": 8 * 1024**3}
MEASUREMENT = re.compile(
    r"^(capture|replay) wall (\d+(?:\.\d+)?) s, max RSS (\d+) KiB, exit (\d+)\n"
    r"cgroup peak bytes (\d+)$", re.M
)


def measurements(path, methods=METHODS):
    blocks = re.split(r"^(first-order|muscl|weno-js5)$", path.read_text(), flags=re.M)
    if blocks[1::2] != list(methods):
        raise ValueError(f"{path}: missing, duplicate or reordered method")
    readings = {}
    for method, block in zip(blocks[1::2], blocks[2::2], strict=True):
        matches = MEASUREMENT.findall(block)
        if tuple(operation for operation, *_ in matches) != OPERATIONS:
            raise ValueError(f"{path}: incomplete capture or replay for {method}")
        for operation, wall, rss, status, charged in matches:
            if status != "0":
                raise ValueError(f"{path}: {method} {operation} failed with status {status}")
            data = (float(wall), int(rss), int(charged))
            if min(data) <= 0:
                raise ValueError(f"{path}: {method} {operation} has a missing measurement")
            readings[method, operation] = dict(zip(LIMITS, data, strict=True))
    return readings


def allocate(low, high):
    rows = []
    for method, operation in high:
        readings = high[method, operation]
        # The fourfold cell increase is identical on both successive grids.
        projected = {key: value * max(4, value / low[method, operation][key])
                     for key, value in readings.items()}
        allowed = all(projected[key] < 0.9 * limit for key, limit in LIMITS.items())
        rows.append({"method": method, "operation": operation, "allowed": allowed,
                     "measured_32": low[method, operation], "measured_64": readings, "projected_128": projected})
    return {"limit": LIMITS, "usable_fraction": 0.9, "rows": rows,
            "allowed": all(row["allowed"] for row in rows)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("grid32", type=Path)
    parser.add_argument("grid64", type=Path)
    parser.add_argument("--method", choices=METHODS, action="append")
    args = parser.parse_args()
    methods = args.method or METHODS
    allocation = allocate(measurements(args.grid32, methods), measurements(args.grid64, methods))
    print(json.dumps(allocation, sort_keys=True, indent=2))
    raise SystemExit(0 if allocation["allowed"] else 4)
