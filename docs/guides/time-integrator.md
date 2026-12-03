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
`ssprk2` or `ssprk3`. Both models accept `--muscl` (minmod), an explicit
`--limiter none|minmod|mc|superbee|vanleer|vanalbada`, `--weno` with
`ε = 1e-6`, or first order by default. `--widths CSV` supplies one positive
width per cell on the unit interval.

Let `h` be the minimum width and `s(v)` the maximum Rusanov speed over faces,
using the selected traces of the field `v`.

- With fixed steps, take `dt = NU * h / s(u0)` and run exactly `K` steps. A zero
  initial speed requires `--final-time`.
- With fixed final time, set `dt0 = NU * h / s(u0)`, `n = ceil(T / dt0)`, and
  `dt = T / n`. A zero initial speed gives one step of length `T`.
- With adaptive final time, recompute the cap at each step's starting field
  and clip it to the remaining time. Use the remaining time when the speed is
  zero. Each policy with a target records exactly that target at completion.

Legacy Burgers chooses its fixed timestep from the means. Unified Burgers uses the
reconstructed face speeds, which can change the timestep for the same CFL input
even when both modes call the same update kernel.

Every FE input is checked, including the intermediate SSP inputs. A CFL
stop occurs when `dt * s(v) > NU * h * (1 + 1e-12)`. The small allowance
accounts for binary64 roundoff at the threshold. Euler also checks finite
components, positive density and positive pressure at initialization, at
every FE input and after each whole step. A stop reports the step and stage,
identifies the offending cell or the left owner of the fastest face, and
exits with code 2. See [saved run output](run-output.md) for partial diagnostics
and the recorded stage CFL. These checks do not imply additional stability
or machine-arithmetic guarantees.
