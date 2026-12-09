"""Run and independently compare the compiled U5 shadow fixture."""

import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmarks/ReviewCases"))
from u5_shadow_burgers_oracle import METHODS, centers, observations

CASES = {f"{method}_{name}": (method, external)
         for method in METHODS for name, external in (("internal", False), ("external", True))}


def check_compiled(compiled):
    assert set(compiled) == {"fixed_grid_controls", *CASES}
    assert compiled["fixed_grid_controls"] is True
    for name, (method, external) in CASES.items():
        row = dict(compiled[name])
        elapsed = row.pop("checker_ns")
        assert type(elapsed) is int and elapsed > 0, name
        assert row == observations(method, external), name


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def fixture():
    return json.dumps({method: list(centers(method, True)) for method in METHODS},
                      sort_keys=True, separators=(",", ":")).encode()


def main():
    binary = Path(sys.argv[1] if len(sys.argv) > 1 else ".lake/build/bin/e1ShadowBurgersReplay").resolve()
    inputs = fixture()
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "external-centers.json"
        path.write_bytes(inputs)
        compiled = json.loads(subprocess.check_output([binary, path], timeout=120))
    check_compiled(compiled)
    report = {
        "source_sha": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
        "source_tree": subprocess.check_output(["git", "rev-parse", "HEAD^{tree}"], text=True).strip(),
        "toolchain_sha256": digest("lean-toolchain"),
        "fixture_sha256": hashlib.sha256(inputs).hexdigest(),
        "executable_sha256": digest(binary),
        "runner": {"platform": platform.platform(), "architecture": platform.machine(),
                   "image": os.environ.get("ImageVersion", "local")},
        "compiled": compiled,
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
