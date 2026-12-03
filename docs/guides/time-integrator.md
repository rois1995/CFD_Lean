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

With a unified flag present, supply only the cell count as a positional argument.
Use exactly one of `--final-time T` and `--steps K`. The integrator defaults to
SSPRK3, the policy to fixed, and the CFL limit to 0.4. Use `--integrator fe`,
`ssprk2` or `ssprk3`. In unified mode, bare `--muscl` uses the unlimited
limiter for both models. `--limiter none|minmod|mc|superbee|vanleer|vanalbada`
selects that limiter with or without `--muscl`. Legacy Euler `--muscl` uses
minmod until the planned legacy CLI retirement after PR-B. Both unified models
also accept `--weno` with `ε = 1e-6`, or first order by default. `--widths CSV`
supplies one positive width per cell on the unit interval.

`--cfl` and `--final-time` accept `d`, `d.`, `d.f` or `.f` with an optional exponent (`1e-3`, `2.5E-1`). The value is
correctly rounded to binary64 (round to nearest, ties to even). A run may plan or take at most 10^9 time steps: a fixed
policy that needs more fails at planning time, and an adaptive run fails when its step counter passes the limit.

`fv1d --case FILE` takes the same settings from a [case file](case-files.md): `time.integrator`, `time.cfl`,
`time.policy` and `final_time` or `steps`. The same timestep rules, stage checks and step limit apply.

Let `h` be the minimum width and `s(v)` the maximum over faces of the Rusanov
dissipation speed used by the flux on the selected traces of the field `v`.
Both models evaluate `s` at each FE input, including the step start and
intermediate SSP stage inputs.

- With fixed steps, take `dt = NU * h / s(u0)` and run exactly `K` steps. A zero
  initial speed requires `--final-time`.
- With fixed final time, set `dt0 = NU * h / s(u0)`, `n = ceil(T / dt0)`, and
  `dt = T / n`. A zero initial speed gives one step of length `T`.
- With adaptive final time, recompute the cap at each step's starting field
  and clip it to the remaining time. Use the remaining time when the speed is
  zero. Each policy with a target records exactly that target at completion.

Legacy Euler already uses face traces on its reconstructed routes. In first order,
the face traces are the adjacent means, so its maximum over means gives the same
speed. Legacy Burgers uses the initial means even for reconstructed routes.
For limited MUSCL on a uniform mesh, traces stay within neighbouring means
and extrema have zero limited slope. The matching speed gives bitwise timestep
parity when the two modes use the same fixed-step policy. The rescaled slopes on
graded meshes can change that maximum even with a limiter. Unlimited MUSCL and
WENO can also change the maximum, so the resulting timestep can be smaller or
larger. Legacy retirement will require refreshing Burgers reference transcripts
where the new speed changes the timestep, including unlimited MUSCL and WENO.

The driver selects `dt`. The refinement theorems take `dt` as an input.
E1 and E1S eligibility is unchanged because first-order traces are the means.
To check the intermediate inputs and still advance through the accepted dispatch,
the driver repeats one FE evaluation per SSPRK2 step and two per SSPRK3 step.

A CFL stop occurs when `dt * s(v) > NU * h * (1 + 1e-12)`. The small allowance
accounts for binary64 roundoff at the threshold. Euler also checks finite
components, positive density and positive pressure at initialization, at
every FE input and after each whole step. A stop reports the step and stage,
identifies the offending cell or the left owner of the fastest face, and
exits with code 2. A failed initial-state or timestep plan also exits with
code 2 before creating output. See [saved run output](run-output.md) for partial diagnostics
and the recorded stage CFL. These checks do not imply additional stability
or machine-arithmetic guarantees.
