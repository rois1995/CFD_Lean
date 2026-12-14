# Add a time integrator

1. Express an explicit SSP method as a [Shu–Osher tableau](../../CFDLean/Exec/FV/Tableau.lean) and use the shared interpreter. Register executable choices in the driver and [case-file schema](case-files.md). Consume the existing [Forward Euler step](../../CFDLean/Time/ForwardEuler.lean) or spatial operator. Keep model- and mesh-specific CFL reasoning at the scheme boundary.
2. Freeze a new integrator's stage formula, coefficients, timing and promised stability claims. State stage CFL, convexity or domain hypotheses explicitly. The [B2 scope](../../specifications/Burgers-B2.md) separates generic SSP arguments from Burgers instantiations.
3. Prove exact-real stage identities and use the [shared SSP contract](../../CFDLean/Exec/FV/Contracts/SSP.lean) when the stage CFL and convexity premises hold. Show which invariant, constant-state, conservation or admissibility facts transfer. A formal order claim needs its own assumptions and proof.
4. Reuse the spatial array kernel at every stage. If the mode is executable, prove composition of the stage refinements and keep adaptive-step selection in the driver where appropriate. Add zero-step, constant-state and independent multi-stage replay controls with explicit time and tolerances. Include a later-stage failure and verify the stop occurs at that stage.
5. Bind the results, update the catalog and integrator capability, and run the [local validation commands](../getting-started.md).

See [composable guarantees](../concepts/composable-guarantees.md) for the witnesses that the assembled path and machine manifest consume.

## Choose a timestep in `fv1d`

```sh
lake exe fv1d --case cases/burgers-sine.json --cells 40
lake exe fv1d --case cases/euler-density-wave.json --cells 40
```

Set `time.integrator` to `fe`, `ssprk2` or `ssprk3`. Set `time.cfl`, optionally
`time.cfl_max` and `time.policy`, and exactly one of `time.final_time` and `time.steps`.
A run may plan or take at most 10^9 time steps. A fixed policy that needs more fails at
planning time, and an adaptive run fails when its step counter passes the limit.
[Case-file guide](case-files.md) · [Driver amendment 3](../../specifications/FV1D-driver-amendment-3.md)

Let `h` be the minimum width and `s(v)` the maximum over faces of the Rusanov
dissipation speed used by the flux on the selected traces of the field `v`.
Both models evaluate `s` at each FE input, including the step start and
intermediate SSP stage inputs. `time.cfl` sets the planning CFL in all three policies.

- With fixed steps, take `dt = NU * h / s(u0)` and run exactly `K` steps. A zero
  initial speed requires `time.final_time` for a positive step count. Set `time.steps` to 0 for an initial-state run.
- With fixed final time, set `dt0 = NU * h / s(u0)`, `n = ceil(T / dt0)`, and
  `dt = T / n`. A zero initial speed gives one step of length `T`.
- With adaptive final time, recompute the cap at each step's starting field
  and clip it to the remaining time. Use the remaining time when the speed is
  zero. Each policy with a target records exactly that target at completion.

The driver selects `dt`. The refinement theorems take `dt` as an input.
E1 and E1S eligibility is unchanged because first-order traces are the means.
To check the intermediate inputs and still advance through the accepted dispatch,
the driver repeats one FE evaluation per SSPRK2 step and two per SSPRK3 step.

### Stage stop threshold

`time.cfl_max` sets the stage stop threshold and defaults to 1. Both CFL values must be finite and positive,
and `NU ≤ NUMAX`. The stage check stops at `dt * s(v) > NUMAX * h * (1 + 1e-12)`. The small allowance
accounts for binary64 roundoff. Diagnostics record the effective CFL, and the driver warns once on completion
if any FE input exceeded the planning CFL beyond that allowance and stayed at or below `NUMAX`.
Set `time.cfl_max` equal to `time.cfl` to restore the previous strict stop.
A planning CFL above 1 is the only compatibility exception for previously completed runs and requires an explicit threshold at least as large.

The default of 1 follows the first-order Rusanov FE limits in exact arithmetic. The monotone Burgers flux and
the interface condition `dt * a_i ≤ dx` give the [B1 TVD result](../../specifications/Burgers-B1.md#frozen-decisions).
The B1 maximum-principle result uses the stricter bound of 1/2. For uniform Euler, bounding each face speed by
`s(v)` gives the [FVP-P positivity hypothesis](../../specifications/FV1D-positivity.md),
`dt * (a(i−1) + a(i)) ≤ 2 * dx`, when `dt * s(v) / dx ≤ 1`. SSPRK2 and SSPRK3 have SSP coefficient 1,
so the FE condition applies at every FE input. The E1S checker applies its CFL rule independently.

For MUSCL and WENO, `NUMAX` serves only as a runaway guard. Stability requires separate scheme hypotheses.
The sufficient TVD constants in [B3b](../../specifications/Burgers-B3b.md) remain theorem hypotheses:
1/6 for minmod, 2/13 for van Albada, and 1/8 for MC, superbee and van Leer.

Use fixed steps for a prescribed step count, or fixed final time for uniform spacing in time up to a target.
Use adaptive final time when wave speeds vary enough to warrant recalculating the timestep at each step.
The unlimited MUSCL fixture uses fixed steps at a planning CFL of 0.12 with the default stage stop threshold.

```sh
lake exe fv1d --case cases/burgers-sine-unlimited-fixed.json --dump
```

Euler also checks finite components, positive density and positive pressure at initialization, at every FE input
and after each whole step. A stage stop reports the step, stage and offending cell or fastest-face owner. A CFL
stop also reports the effective CFL, `NU` and `NUMAX`. Stage stops exit with code 2. A failed initial-state or
timestep plan also exits with code 2 before creating output. See [saved run output](run-output.md) for partial
diagnostics and the recorded stage CFL.
