# MD-MUSCL-X driver amendment 1 — periodic 2D case files

The owner selected a JSON case-file interface for periodic `fv2d` after the
[MD-MUSCL-X-D driver acceptance](../reviews/MD-MUSCL-X/Driver_Acceptance.md) and
[the case-only fv1d migration](FV1D-driver-amendment-3.md). This amends the native driver and empirical validation
requirements in the [MD-MUSCL-X contract](MD-muscl-exec-proposal.md#native-driver-and-empirical-validation).
The amendment and its implementation share one PR, following [PR #135](https://github.com/rois1995/CFD_Lean/pull/135).

```text
fv2d --case FILE [--cells N] [--snapshot-every K] [--dump] [--output DIR]
```

The periodic route takes its velocity, geometry, reconstruction, initial condition, optional exact solution and time
settings from a [schema version 2 case](../docs/guides/case-files.md#periodic-2d-schema-version-2). Retired periodic
flags report their replacement keys. Triangles and patch remain frozen single-step scalar and Euler fixtures,
including their original invocations and dumps. The periodic route has no certification budgets.

| Frozen driver obligation | Amended invocation or setting |
| --- | --- |
| Scalar and Euler triangles and patch | `fv2d --model scalar|euler [--mesh triangles|patch] [--dump]` retains the pinned fixture paths. |
| Cartesian and sheared first-order Forward Euler defaults | `fv2d --case cases/advection2d-sine-cosine-fe.json --cells N` or `fv2d --case cases/advection2d-sine-cosine-sheared-fe.json --cells N`. [Cartesian FE](../cases/advection2d-sine-cosine-fe.json) · [Sheared FE](../cases/advection2d-sine-cosine-sheared-fe.json) |
| Periodic options and alternate integrators | Use `mesh.cells` (or `--cells N`) and `mesh.shear`, `scheme.reconstruction` and `scheme.limiter`, and `time.integrator` (`fe`, `ssprk2`, `ssprk3`). Numeric time and CFL settings are under `time`. |
| Smooth initial and reference means | The [benchmark case](../cases/advection2d-sine-cosine.json) samples the sine-cosine field and its translated solution by tensor-product Gauss quadrature. Sheared cases set the expression constant `s` and `mesh.shear` to 0.5. |
| Cartesian study, three SSPRK3 series | Run each case at `--cells N` for `N = 16,32,64,128`. [First order](../cases/advection2d-sine-cosine.json) · [Unlimited MUSCL](../cases/advection2d-sine-cosine-muscl.json) · [Barth–Jespersen](../cases/advection2d-sine-cosine-bj.json) |
| Sheared study, three SSPRK3 series | Run each case at `--cells N` for `N = 16,32,64,128`. [First order](../cases/advection2d-sine-cosine-sheared.json) · [Unlimited MUSCL](../cases/advection2d-sine-cosine-sheared-muscl.json) · [Barth–Jespersen](../cases/advection2d-sine-cosine-sheared-bj.json) |
| Structured output and native diagnostics | Append `--output DIR` to save the geometry, snapshots, diagnostics and the sampled exact solution at completion. Append `--dump` for the final cell values. |

## Timestep and checks

Let `q = 1/N` and `speed = |ax − s*ay| + |ay|` for constant velocity `(ax, ay)` and shear `s`. The driver
computes its initial cap as `dt0 = C * q / speed`, where `C = time.cfl`. With adaptive policy, each step is
`min(T − t, dt0)`, clipped to reach the declared final time. The benchmark cases select adaptive policy with
`C = 1/4`, `T = 1/2` and velocity `(1, −1)`. The preserved expression order reproduces the former timestep
sequence bitwise.

With fixed policy and `time.final_time`, use `dt = T / ceil(T / dt0)`. With fixed policy and `time.steps`,
take that many steps of length `dt0`. Zero speed allows a single step to a declared final time. Zero fixed
steps validate and save the initial state at time zero. All policies share the `10^9` step cap.

The effective CFL is `ν = dt * speed / q`. The stage stop threshold `time.cfl_max` defaults to 1 and must
be at least the planning CFL. The periodic route applies the same checks as the 1D driver, including the
binary64 allowance in the CFL comparison. Constant velocity gives the same speed at every FE input.
Geometry and sampled states must be finite, and timesteps must advance time. These driver checks do not assert
stability for a given run.

## Binary64 behavior

- The accepted generator supplies centres, and vertices use the former order `(i*q + s*(j*q), j*q)`.
  The benchmark records compare mesh CSV bytes and binary64 `(time, dt)` word streams against
  [pins from the previous driver](../benchmarks/fv2d/periodic-case-baseline.json) at `f380a64`. The two N = 16
  captures use SSPRK3 and the other captures use Forward Euler. The constant-speed clock and geometry
  are shared by all methods. The time digest packs each row as two big-endian binary64 words, including step zero.
- An eight-by-eight tensor-product Gauss rule samples each initial or transported field over the physical parallelogram.
  Across both mesh families and all four study resolutions, the maximum difference from the former sinc formula
  is `2.23e-15` absolute for both the initial and the reference means. The replay bound is `5e-15`.
  The velocity, geometry, timestep and step kernel are the same inputs and operators used by the earlier study.
  Paired native runs of all six methods and meshes at N = 16 and 32 measured a maximum final-state component
  difference of `3.78e-15` absolute. The replay bound for those paired final states is `1e-14`.
- The [study record](../reviews/MD-MUSCL-X/Driver_Case_Study.md) compares the 24 case runs with the
  [frozen flag study](../reviews/MD-MUSCL-X/Driver_Study.md). The replay bounds are `1e-12` absolute in each
  reported error norm and `1e-9` absolute in each successive-grid order.
  The latter allows for the logarithmic amplification of small changes in the norms.

## Scope

Accepted kernel claims, trusted statements, result bindings and raw theorem types retain their scope.
The case reader and native timestep policy are driver code. The accepted periodic mesh generator, seam,
Forward Euler and SSP kernels supply the updates. Historical contracts, study records and verdicts retain their
original invocations and revision pins. The existing 1D cases and the frozen 2D fixtures retain their interfaces.
