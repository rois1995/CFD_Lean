# Add a time integrator

1. Put generic stage composition in [Time](../../CFDLean/Time/SSP.lean). Consume the existing [Forward Euler step](../../CFDLean/Time/ForwardEuler.lean) or spatial operator. Keep model- and mesh-specific CFL reasoning at the scheme boundary.
2. Freeze a new integrator's stage formula, coefficients, timing and promised stability claims. State stage CFL, convexity or domain hypotheses explicitly. The [B2 scope](../../specifications/Burgers-B2.md) separates generic SSP arguments from Burgers instantiations.
3. Prove exact-real stage identities and the claimed invariant, constant-state, conservation or admissibility transfer. A formal order claim needs its own assumptions and proof.
4. Reuse the spatial array kernel at every stage. If the mode is executable, prove composition of the stage refinements and keep adaptive-step selection in the driver where appropriate. Add zero-step, constant-state and independent multi-stage replay controls with explicit time and tolerances.
5. Bind the results, update the catalog and integrator capability, and run the [local validation commands](../getting-started.md).


## Choose a timestep in `fv1d`

```sh
lake exe fv1d --model burgers 40 --steps 10 --cfl .2
lake exe fv1d --model euler 40 --integrator fe --timestep adaptive --final-time .125 --weno
```

The cell count is the only positional argument. It defaults to 200 for Burgers and four for Euler.
Use exactly one of `--final-time T` and `--steps K`. The integrator defaults to
SSPRK3, the policy to fixed, and the planning CFL to 0.4. Use `--integrator fe`,
`ssprk2` or `ssprk3`. Bare `--muscl` selects the unlimited limiter for both models.
`--limiter none|minmod|mc|superbee|vanleer|vanalbada` selects that limiter with
or without `--muscl`. Both models accept `--weno` with `ε = 1e-6`, or first order by default.
`--widths CSV` supplies one positive width per cell on the unit interval.
[Migration from positional steps and CFL](../../specifications/FV1D-driver-amendment-2.md)

`--cfl`, `--cfl-max` and `--final-time` accept `d`, `d.`, `d.f` or `.f` with an optional exponent (`1e-3`, `2.5E-1`). The value is
correctly rounded to binary64 (round to nearest, ties to even). A run may plan or take at most 10^9 time steps: a fixed
policy that needs more fails at planning time, and an adaptive run fails when its step counter passes the limit.

`fv1d --case FILE` takes the same settings from a [case file](case-files.md): `time.integrator`, `time.cfl`, `time.cfl_max`,
`time.policy` and `final_time` or `steps`. The same timestep rules, stage checks and step limit apply.

Let `h` be the minimum width and `s(v)` the maximum over faces of the Rusanov
dissipation speed used by the flux on the selected traces of the field `v`.
Both models evaluate `s` at each FE input, including the step start and
intermediate SSP stage inputs. `--cfl NU` sets the planning CFL in all three policies.

- With fixed steps, take `dt = NU * h / s(u0)` and run exactly `K` steps. A zero
  initial speed requires `--final-time` for a positive step count. Use `--steps 0` for an initial-state run.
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

`--cfl-max NUMAX` sets the stage stop threshold and defaults to 1. Both CFL values must be finite and positive,
and `NU ≤ NUMAX`. The stage check stops at `dt * s(v) > NUMAX * h * (1 + 1e-12)`. The small allowance
accounts for binary64 roundoff. Diagnostics record the effective CFL, and the driver warns once on completion
if any FE input exceeded the planning CFL beyond that allowance and stayed at or below `NUMAX`.
Set `--cfl-max` equal to `--cfl` to restore the previous strict stop.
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
The original unlimited MUSCL fixture now completes at its original fixed-step planning CFL:

```sh
lake exe fv1d --model burgers 27 --steps 13 --cfl .12 --muscl --dump
```

Euler also checks finite components, positive density and positive pressure at initialization, at every FE input
and after each whole step. A stage stop reports the step, stage and offending cell or fastest-face owner. A CFL
stop also reports the effective CFL, `NU` and `NUMAX`. Stage stops exit with code 2. A failed initial-state or
timestep plan also exits with code 2 before creating output. See [saved run output](run-output.md) for partial
diagnostics and the recorded stage CFL.
