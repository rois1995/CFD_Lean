# FV1D driver amendment 3 — require a JSON case file

The owner selected a case-file-only interface after [case loading in PR #128](https://github.com/rois1995/CFD_Lean/pull/128),
[separate planning and stop CFLs in PR #132](https://github.com/rois1995/CFD_Lean/pull/132), and
[case convergence in PR #133](https://github.com/rois1995/CFD_Lean/pull/133). This amendment carries forward the driver
obligations in [amendment 2](FV1D-driver-amendment-2.md) and migrates them in the same PR, following
[PR #49](https://github.com/rois1995/CFD_Lean/pull/49) and [PR #129](https://github.com/rois1995/CFD_Lean/pull/129).

```text
fv1d --case FILE [--cells N] [--snapshot-every K] [--dump] [--output DIR] [--e1-budget NUM/DEN] [--e1s-budget NUM/DEN]
```

All other inputs come from the case. Retired flags and positional arguments report their replacement keys and point to
the [case-file guide](../docs/guides/case-files.md). With no arguments the driver prints usage.

| Prior driver obligation | Amended invocation |
| --- | --- |
| [E0-X](Burgers-E0.md#executable-e0-x), first-order Burgers | `fv1d --case cases/burgers-sine.json`. This case uses center sampling, first order, SSPRK3 and 200 fixed steps at CFL 0.4. The [short transcript case](../cases/burgers-sine-first-order-short.json) uses 27 cells and 13 steps. |
| [E0b-X](Burgers-E0b-amendment-1.md), minmod MUSCL | `fv1d --case cases/burgers-sine-minmod.json --dump`. [Minmod case](../cases/burgers-sine-minmod.json) |
| [E0c-X](Burgers-E0c.md#executable-e0c-x), selectable MUSCL | Use the [minmod case](../cases/burgers-sine-minmod.json) and change `scheme.limiter` to `mc`, `superbee`, `vanleer` or `vanalbada`. The [unlimited case](../cases/burgers-sine-unlimited.json) uses `none` and fixed final time 0.0382 for the transcript. Invoke each variant with `fv1d --case FILE --dump`. |
| [FVA driver preservation](FV1D-array.md#kernel-and-representation) | Use the [Burgers sine](../cases/burgers-sine.json) with `--cells N` where needed. Choose `time.steps` or `time.final_time` in the file. Set `mesh.grading` to `{"kind":"widths","values":[…]}` for explicit widths, and `scheme.reconstruction` for first order, MUSCL or WENO-JS5. The accepted kernels and `--dump` are available through the case interface. |
| Euler density wave | `fv1d --case cases/euler-density-wave.json --cells N --dump`. The [case](../cases/euler-density-wave.json) uses five-point Gauss sampling, FE, adaptive CFL 0.4 and final time 0.125. For reconstructed variants set `scheme.reconstruction` to `muscl` with `scheme.limiter: "minmod"`, or to `weno-js5`. |
| [E1 example](../docs/guides/run-output.md#e1-evidence-for-the-first-burgers-stage) | `fv1d --case cases/burgers-sine-e1.json --output runs/burgers-e1 --e1-budget 1/1000000000000`. [E1 case](../cases/burgers-sine-e1.json) |
| [E1S example](../docs/guides/run-output.md#e1s-evidence-for-the-burgers-ssprk3-trajectory) | `fv1d --case cases/burgers-sine-e1s.json --output runs/burgers-e1s --e1s-budget 1/1000000000000`. [E1S case](../cases/burgers-sine-e1s.json) |
| Zero-step run | `fv1d --case cases/burgers-sine-zero.json --dump`. [Zero-step case](../cases/burgers-sine-zero.json) |

Set `CFDLEAN_REVISION` to the full build revision for E1 and E1S. A case with `"steps": 0` uses the fixed policy,
validates the initial state, and completes at time zero with only step zero. It is ineligible for E1 and E1S.

## Binary64 behavior

- The Burgers sine now evaluates `0.5 + sin(2*pi*x)` at the resolved center `x = (i + 0.5) * dx`. The former built-in
  rounded `(tau * (i + 0.5)) * dx`. At N = 200 the difference is bounded by 256 ulp and 1e-15 absolute
  (measured maxima 224 ulp and 8.33e-16). Changing the initial words can also move the maximum face speed by ulps and
  thus the planned timestep. The transcript replays at N = 1, 27 and 200 took the same steps with identical
  timestep words. [Initialization regression](../scripts/test_case_file.py)
- The [case transcript](../benchmarks/fv1d/burgers-uniform-case.txt) compares every numerical row against the
  [amendment-2 transcript](../benchmarks/fv1d/burgers-uniform-unified.txt) with absolute tolerance `2e-12`.
  Direct binary64 replay against the amendment-2 driver at `22bf0fcf` measured maximum final cell differences of
  `1.17e-15` for first order, `1.00e-15` across the five limited MUSCL schemes and `4.45e-16` for unlimited MUSCL.
  The tolerance allows for those measured differences, their accumulation in the diagnostic reductions, and the
  transcript's rounding to 13 significant digits. The printed numerical rows agreed in the replay. The first-order
  perturbation is consistent with L1 contractivity where the monotone FE CFL applies. The MUSCL bounds are measured
  for these fixtures. [Transcript test](../scripts/test_fv1d.py)
- Euler initial and final reference samples use five-point Gauss quadrature in place of the former analytic mean
  evaluation. At N = 80, the #128 comparison bounds initial, final and reference values by `1e-13` absolute per
  component and each nonzero timestep by `1e-14` relative. The case retains 95 steps and final time 0.125.
  [PR #128 regressions](https://github.com/rois1995/CFD_Lean/blob/edb61fdd91c05d30e93f523a592b91d975efbbc7/scripts/test_case_runs.py#L250-L303)
- E1 and E1S take the words produced by the case evaluator. Their initialization can differ as above for other
  resolutions. The committed N = 4 examples use power-of-two widths, and their input, timestep and observed stage
  words agree with the amendment-2 pins (zero ulp in the replay). Both checkers accept at the documented budgets.
  [Certificate regressions](../scripts/test_run_output.py)
- Stdout retains the model, scheme, integrator, cell count, completed steps and time. Cases with an exact solution
  also print their existing L1 error line. The five original case files retain their saved numerical output bit
  for bit. [Case regressions](../scripts/test_case_runs.py)
- Convergence takes a JSON case. The Euler wave uses its case reference via `--reference exact`. The
  [pre-shock Burgers case](../cases/burgers-sine-characteristics.json) uses `--reference burgers-characteristics`
  for `initial_condition.u = 0.5 + sin(2*pi*x)` and `time.final_time < 1/(2*pi)`. At N = 8 and 16 and T = 0.04, first
  order, minmod and WENO-JS5 reproduce the former 4 and 8 step counts and the L1, L2 and Linf orders within `1e-10`.
  The replay uses fixed final time, with planning CFL 0.12 for first order and minmod and 0.13 for matching the
  former WENO step count on these two grids. [Convergence regressions](../tools/test_convergence.py)

## Scope

Historical contracts, transcripts, E1/E1S archived examples and verdicts retain their original spelling and
revision pins. Mathematical results, trusted kernels, the accepted dispatch and stage replay, refinement claims,
theorem bindings and raw theorem types retain their scope. The E1, E1S, E1M and E1I checkers and archived evidence
retain their existing scope. Certificates start from represented binary64 words.
