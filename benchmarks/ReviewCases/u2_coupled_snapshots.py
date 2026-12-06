"""Check the exact rational test snapshots against the frozen U2 reference oracle."""

from fractions import Fraction
import hashlib
from pathlib import Path
import re
import runpy
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
REVISION = "4c9db75e57d98ff5c30e8a503b69e2d261f84781"


def words(values):
    if isinstance(values, dict):
        values = [values[key] for key in sorted(values)]
    if isinstance(values, (tuple, list)):
        for value in values:
            yield from words(value)
    else:
        rational = Fraction(values)
        yield f"{rational.numerator}/{rational.denominator}"


def reference_snapshots():
    root = HERE.parents[1]
    source = subprocess.check_output(
        ["git", "show", f"{REVISION}:benchmarks/ReviewCases/md_unify_2d_oracle.py"],
        cwd=root,
    )
    with tempfile.TemporaryDirectory() as work:
        script = Path(work) / "oracle.py"
        script.write_bytes(source)
        oracle = runpy.run_path(str(script))

    oracle["check_coupled"]()
    for shear in (Fraction(0), Fraction(1, 2)):
        mesh = oracle["fixture"](shear)
        zero = ((0, 0),) * 4
        supplied = ((0, 0), (0, 1), (0, 0), (1, 0))
        for label, mode, factors in (
            ("first", "first", None),
            ("unlimited", "none", None),
            ("bj", "bj", None),
            ("zero", "bj", zero),
            ("supplied", "bj", supplied),
        ):
            initial = oracle["INITIAL"]
            spatial = oracle["spatial"](mesh, initial, mode, factors)
            stages = oracle["stages"](
                initial, lambda state: oracle["step"](mesh, state, mode, oracle["DT"], factors)
            )
            data = ",".join(words((spatial, stages)))
            yield str(shear), label, hashlib.sha256(data.encode("ascii")).hexdigest()


def main():
    source = (HERE / "Indexed2D.lean").read_text(encoding="utf-8")
    recorded = re.findall(r'#guard snapshotCoupled \(([\d/]+)\) \.([a-z]+) ==\s*\("([0-9a-f]{64})", true\)', source)
    assert recorded == list(reference_snapshots()), "Coupled Lean snapshots differ from the frozen rational oracle"


if __name__ == "__main__":
    main()
