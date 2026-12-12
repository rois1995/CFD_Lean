"""Cross-check a simultaneous reconstruction, limiter and tableau substitution."""

from fractions import Fraction as Q
import json
import subprocess
from pathlib import Path
import tempfile

from contracts_manifest_replay import (
    B, INTERVAL, M, S, SHADOW, burgers, decoded, invoke, require,
)
from e1im_muscl_oracle import advance, enclosure, exact_step, mix


def check(executable, revision):
    case = burgers("vanleer", integrator="ssprk3", cells=4, steps=1, cfl=0.125, u="x")
    with tempfile.TemporaryDirectory() as work:
        result = invoke(executable, revision, Path(work), case,
                        {B: INTERVAL, M: INTERVAL, S: SHADOW, "a-priori": {}})["guarantees"]

    saved = result["replay"]
    reports = result["results"]
    require(result["exact_real"]["disposition"] == "conditional", "combined exact-real dispatch")
    require("CFDLean.Exec.FV1D.burgersStep_shared_dispatch"
            in {claim["declaration"] for claim in result["exact_real"]["statements"]},
            "combined exact-real witness")
    require(saved["reconstruction"] == "muscl" and saved["selected_limiter"] == "vanleer"
            and reports[M]["status"] == "accepted" and reports[M]["selected_limiter"] == "vanleer",
            "combined path witness")
    for method in (B, S):
        require((reports[method]["status"], reports[method]["reason"]) ==
                ("unavailable", "requires-first-order-reconstruction"), f"{method} witness leaked")
    require((reports["a-priori"]["status"], reports["a-priori"]["reason"]) ==
            ("unavailable", "quantitative-trajectory-bound-unavailable"), "a priori witness leaked")

    step, = saved["steps"]
    old = list(map(decoded, saved["initial_words"]))
    out = list(map(decoded, step["output_words"]))
    dx, dt = decoded(saved["width_word"]), decoded(step["dt_word"])
    require(old == [Q(1, 8), Q(3, 8), Q(5, 8), Q(7, 8)] and dx == Q(1, 4)
            and step["input_words"] == saved["initial_words"], "combined path actual inputs")
    exact = advance("ssprk3", lambda u: exact_step("vanLeer", dx, dt, u), mix, old)
    require(dx * sum(exact) == dx * sum(old), "exact weighted conservation")
    (_, width, bound), = enclosure("vanLeer", "ssprk3", dx, [dt], old, [out])
    require(reports[M]["prefixes"] == [
        {"prefix": 0, "enclosure_width": "0", "componentwise_absolute_error": "0"},
        {"prefix": 1, "enclosure_width": str(width), "componentwise_absolute_error": str(bound)},
    ], "combined dyadic oracle")
    require(max(abs(x - y) for x, y in zip(out, exact, strict=True)) <= bound,
            "combined binary64 error against the exact discrete reference")
    stop_case = burgers("none", cells=4, steps=1, cfl=0.25, u="if x < 0.5 then -1 else 1")
    stop_case["time"]["cfl_max"] = 0.26
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        invoke(executable, revision, root, stop_case)
        casefile = root / "case.json"
        for method in ("ssprk2", "ssprk3"):
            stop_case["time"]["integrator"] = method
            casefile.write_text(json.dumps(stop_case), encoding="utf-8")
            outcome = subprocess.run([executable, "--case", casefile.name, "--output", method],
                                     cwd=root, capture_output=True, text=True, check=False)
            require(outcome.returncode == 2 and "step 1 stage 2 cell 0: CFL stop" in outcome.stderr
                    and not (root / method / "run.json").exists(), f"{method} failed stage disposition")
    return {"combined_burgers_muscl_ssprk3": "passed", "certified_prefixes": 2,
            "later_stage_cfl": 2}


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("revision")
    options = parser.parse_args()
    print(json.dumps(check(options.executable.resolve(), options.revision), sort_keys=True))
