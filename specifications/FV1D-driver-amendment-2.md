# FV1D driver amendment 2 — retire the positional CLI

The owner selected retirement of the legacy positional CLI after independent acceptance of the unified numerical
interface in [PR #127](https://github.com/rois1995/CFD_Lean/pull/127), merged at
`009fcba446aea48126e47b9a4b6b3776e4ae7bf7`, and case files in
[PR #128](https://github.com/rois1995/CFD_Lean/pull/128), merged at
`edb61fdd91c05d30e93f523a592b91d975efbbc7`. This amends the driver obligations carried forward in
[amendment 1](FV1D-driver-amendment.md). The migration follows the single-PR precedent of
[PR #49](https://github.com/rois1995/CFD_Lean/pull/49).

| Prior driver obligation | Amended invocation |
| --- | --- |
| [E0-X](Burgers-E0.md#executable-e0-x), first-order Burgers | `fv1d --model burgers N --steps K --cfl NU` uses SSPRK3 and the fixed policy by default. Append `--dump` for the final cell values. |
| [E0b-X](Burgers-E0b-amendment-1.md), minmod MUSCL | Append `--limiter minmod` to the E0-X command. |
| [E0c-X](Burgers-E0c.md#executable-e0c-x), selectable MUSCL | Append `--limiter NAME` with `none`, `minmod`, `mc`, `superbee`, `vanleer` or `vanalbada`. Bare `--muscl` still selects unlimited Burgers MUSCL. |
| [FVA driver preservation](FV1D-array.md#kernel-and-representation) | The built-in Burgers driver preserves scheme selection, `--widths`, `--dump`, CFL 0.4 and SSPRK3 as defaults, and the accepted kernel entry points through `burgersStep`. Use `--steps` or `--final-time` to select the schedule. |
| Built-in Euler density wave | `fv1d --model euler N --integrator fe --timestep adaptive --cfl 0.4 --final-time 0.125`. Append `--limiter minmod` where the previous command used `--muscl`. Retain `--weno`, `--widths` and `--dump` where used. |
| [E1 example](../docs/guides/run-output.md#e1-evidence-for-the-first-burgers-stage) | `fv1d --model burgers 4 --steps 2 --cfl .12 --output runs/burgers-e1 --e1-budget 1/1000000000000` |
| [E1S example](../docs/guides/run-output.md#e1s-evidence-for-the-burgers-ssprk3-trajectory) | `fv1d --model burgers 4 --steps 2 --cfl .2 --output runs/burgers-e1s --e1s-budget 1/1000000000000` |

For E1 and E1S, set `CFDLEAN_REVISION` to the full revision used for the build. The built-in driver keeps
the default cell counts of 200 for Burgers and four for Euler. Every built-in run now requires exactly one of
`--steps` or `--final-time`. The no-argument Burgers error shows the equivalent command
`fv1d --model burgers 200 --steps 200 --cfl 0.4`. `--steps 0` is a fixed-policy initial-state run at time zero.
It can dump the initial state and save a completed run with only step zero. `fv1d --case FILE` selects the same
driver through the case schema, with the case file supplying the numerical settings.

## Binary64 behavior

- Burgers SSPRK3 first order and all five limited MUSCL schemes on the uniform mesh preserve the tested binary64
  timesteps and snapshots. The [PR #127 parity tests](https://github.com/rois1995/CFD_Lean/blob/009fcba446aea48126e47b9a4b6b3776e4ae7bf7/scripts/test_run_output.py#L192-L226)
  also show parity on their particular graded fixture. Limited MUSCL on other graded meshes can have different
  face-speed maxima. The [PR #128 case tests](https://github.com/rois1995/CFD_Lean/blob/edb61fdd91c05d30e93f523a592b91d975efbbc7/scripts/test_case_runs.py#L250-L303)
  check built-in versus case-file timesteps and bound sampling differences for Burgers and Euler.
- Euler FE first order, minmod and WENO preserve the tested timesteps and snapshots on uniform and graded meshes.
  Bare `--muscl` now selects unlimited reconstruction for Euler. Use `--limiter minmod` to replay the prior Euler
  shorthand. [PR #127 shorthand and adaptive parity tests](https://github.com/rois1995/CFD_Lean/blob/009fcba446aea48126e47b9a4b6b3776e4ae7bf7/scripts/test_run_output.py#L142-L249)
- Burgers unlimited MUSCL and WENO use reconstructed face speeds to select the timestep. The prior driver used cell
  means. The unified timestep can be smaller or larger, as documented in owner decision 4 and its replay in the
  [PR #127 review follow-up](https://github.com/rois1995/CFD_Lean/pull/127). The accepted stage CFL check can stop a
  run. Use a fixed final time with sufficient stage CFL margin when planned fixed steps stop.
- Stdout uses the unified header with model, reconstruction, integrator, cell count, completed steps and time.
  `--dump` adds the final cells. Use `--output` for diagnostic CSV files, binary64 snapshots and, for the Euler
  density wave, the analytic reference. [Saved runs](../docs/guides/run-output.md)

The [frozen Burgers transcript](../benchmarks/fv1d/burgers-uniform.txt) contains pre-migration stdout from the
standalone driver at `f537bea481ffe58337f1627ac6ab8d0a4c2d2af0`, with headings previously rewritten for amendment 1.
The [unified transcript](../benchmarks/fv1d/burgers-uniform-unified.txt) records the current command headings and
stdout, plus timestep and legacy diagnostics reproduced from the saved binary64 states. It compares all numerical
rows exactly for first order and the limited schemes, with a binary64 word digest against the positional driver on
`develop`. The zero-step record has no actual timestep. The two spellings of unlimited MUSCL use
`--final-time .0382 --cfl .12` to complete 13 steps under the stage check. The original fixed-step input stops at
stage 2. On this fixture the unified timestep is smaller by less than `4e-5`, and every final diagnostic and dump
value differs by less than `0.01` in absolute value. The historical transcript has no WENO section.
[Transcript test](../scripts/test_fv1d.py)

## Scope

Historical contracts, result maps and verdicts retain their executable spelling at the accepted revisions. The
E0 result maps already identify `fv1d`, `--model burgers` and the executable root through amendment 1.
Mathematical results, trusted kernels, refinement claims, theorem bindings and raw theorem types retain their scope.
The E1, E1S and E1M checkers and their archived evidence remain the same. Their certificates start from binary64
words, and the current regression binds the E1 and E1S examples to the words produced on `develop`.
