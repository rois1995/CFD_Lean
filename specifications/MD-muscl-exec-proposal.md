# Indexed periodic scalar MUSCL and SSP refinement

**Decision requested.** Independently freeze MD-MUSCL-X-I/E/S at the revision proposed for review.
Exact parent `4e3ce5f1a21d9fed47c5080c9a54dad609679fb3`. The [accepted MD-MUSCL operator](../reviews/MD-MUSCL/Acceptance.md)
supplies the exact-real reference. Reuse the [periodic indexed mesh](../reviews/MD-MESH/Acceptance.md),
[LR-A1 seam data](../reviews/LR/Amendment-1_Acceptance.md), and
[fixed-mesh execution and scatter refinement](../reviews/FGA/Acceptance.md).

## Indexed inputs and stages

For `N ≥ 2` let `n = N*N` and `nf = 2*n`. Use the accepted
`Mesh α n nf 0` and `SeamData α N` generated from the same
`h : 2 ≤ N`, `embed : ℕ → α` and shear `s : α`.
A scalar field is `Mesh2D.Values α n`. Reuse the accepted row-major cell equivalence
`cellIndex` and the east and north face blocks of `faceIndex`.
The typed incidence table for each cell stores exactly the four opposite cell labels
and incident offsets of the accepted MD-MUSCL table. The west and south entries use
the actual head offset of their respective incoming oriented face. Use the existing
neighbor permutations and their inverses for these indices. Keep each of the four slots
even when an opposite cell label is repeated at `N = 2`.

Use `[Scalar α]` and decidable order comparisons. The kernel uses strict comparisons
against zero for the sign split, and the existing non-strict comparison for upwinding.
`Scalar` already supplies division, negation, multiplication, addition, subtraction,
`max` and the SSP coefficients. A minimum uses `−max(−a,−b)`, and `embed 1` supplies one.
The proposal needs no new `Scalar` field. Arithmetic is interpreted exactly only in the
`ℝ` specialization with `embed := fun n => (n : ℝ)`.

Each application of the Forward Euler map `E(dt, mode)` uses its own stage input `U`.

| Mode | Per-face states used by the shared upwind rule |
| --- | --- |
| First order | The two incident cell means. Use the accepted first-order `Mesh2D.step` route. |
| MUSCL with no limiter | Recover a gradient for every cell from the two `SeamData` displacement rows and sample differences, then use factor one at both endpoints. |
| MUSCL with Barth–Jespersen limiting | Recover the same gradients, compute the accepted factor from the center and four neighbor means and the four local deviations, then evaluate the incident traces with the scaled gradients. |

For the two MUSCL modes, use the LR-A1 determinant and Cramer formula in components.
Given rows `d,e`, samples `r = U[j]−U[k]` and `t = U[l]−U[k]`, use
`D = dₓ eᵧ − dᵧ eₓ` and gradient `((eᵧ r−dᵧ t)/D, (dₓ t−eₓ r)/D)`.
Over the reals the generated determinant is positive by MD-MESH-LR.
For Barth–Jespersen limiting, form the deviations and apply the accepted sign split,
including factor one for a zero deviation. Each face endpoint with incident offset `o`
uses `U[k] + (φₖ gₖ)·o`. Compute one integrated transfer per entry with
`Mesh2D.upwind`, then use `Mesh2D.scatter` with the empty boundary vector and
`Mesh2D.advance` for the volume update. Stage-dependent gradients, extrema, factors and
traces are recomputed from the current input. The mesh, seam data, ordered incidence
indices, and velocity are unchanged within a timestep.

For one fixed `dt`, use the existing Shu–Osher convention from `Time.SSP`.
All vector combinations are componentwise with the existing `Scalar` coefficients.

```text
U1     = E(dt, mode) U
U2     = E(dt, mode) U1
SSPRK2 = 1/2 U + 1/2 U2
W      = 3/4 U + 1/4 U2
SSPRK3 = 1/3 U + 2/3 E(dt, mode) W
```

In particular, SSPRK3 evaluates the final Euler stage on `W`. Limited factors from
`U` or `U1` cannot be reused when evaluating that stage. Clip the driver timestep
before choosing the common `dt` supplied to all stages.

## Claims to freeze

Write `read U k = U[cellIndex N k]`.
Use the already accepted indexed geometry and LR-A1 refinements to translate volumes,
oriented faces, labels and offsets. For first order the exact-real reference is
`ScalarAdvection.geometryStep` with the empty boundary map. For unlimited MUSCL it is
`ScalarMUSCL.stepWithFactor` on the periodic geometry with the accepted raw gradient and
the constant-one factor field. For the limited mode it is `PeriodicScalarMUSCL.step`.

| ID | Exact-real claim |
| --- | --- |
| MD-MUSCL-X-I | For each generated cell and each of its four slots, the indexed opposite label equals `cellIndex` applied to the mathematical opposite label, and the interpreted offset equals the corresponding MD-MUSCL offset. Raw indexed gradients agree with `PeriodicScalarMUSCL.rawGradient`, and the limited factors agree with `PeriodicScalarMUSCL.factor`. |
| MD-MUSCL-X-E | For arbitrary real input means, velocity and common timestep, the indexed ordered traces and transfers agree entrywise with their exact-real mode references at `faceIndex`. Scattering and updating agree with the corresponding mathematical residual and Forward Euler update at `cellIndex`. |
| MD-MUSCL-X-S | Reading the indexed SSPRK2 and SSPRK3 results gives exactly `Time.SSP.ssprk2` and `Time.SSP.ssprk3` applied to the same mode's exact-real Forward Euler map, with one common timestep and stage-local reconstruction. These maps preserve constant fields and the volume-weighted scalar amount by the corresponding Forward Euler equalities and the convex combinations. |

The [draft result map](MD-muscl-exec-results.json) reserves the exact-real claims. The
[rational oracle](../benchmarks/ReviewCases/md_muscl_exec_oracle.py) starts from the reviewed
sheared `N = 2` case. It compares all three modes under Forward Euler, SSPRK2 and SSPRK3,
checks constants and amount at each stage, and rejects reusing the initial limiting factors.
The limited factors change from `(0,1,2/5,0)` to `(0,0,1,5/16)` at `U1`, and to
`(0,30743/32673,26272/82953,0)` at `W`. The implementation will replay these inputs,
stage controls and outputs through the indexed kernel.

## Native driver and empirical validation

Keep the existing `fv2d` triangles and patch invocations byte-identical. Add a scalar periodic route
with `--mesh cartesian|sheared --n N`, `--shear S` for the sheared family,
`--recon first|muscl`, `--limiter none|bj` and `--time fe|ssprk2|ssprk3`.
Use the established output infrastructure and retain the existing Euler fixture routes.
The periodic route requires `N ≥ 2` and an explicit finite shear for the sheared family.
Cartesian uses zero shear. If method options are omitted, use first order, no limiter,
and Forward Euler. Barth–Jespersen limiting requires MUSCL reconstruction.
For this benchmark fix `a = (1,−1)`. The defaults are `T = 1/2` and `C = 1/4`, with finite
`T > 0` and `0 < C ≤ 1` accepted for `--final-time T` and `--cfl C`.
Reject unsupported option combinations, nonfinite states or geometry, and timesteps that
are nonpositive, nonfinite, or fail to advance the native time.
Use the driver policy `dt = min(T − t, C q/(|aₓ − s aᵧ| + |aᵧ|))`.
This sets a reproducible timestep. Stability and a CFL guarantee are outside the claim.

Use logical coordinates `ξ = x − s y`, `η = y` on the unit-periodic mesh.
For `u₀ = 1 + sin(2πξ) + (1/2) cos(2πη)`, initialize with cell means and compare
against the exact transported cell averages. The cell `(j,i)` has logical center
`ξc=(i+1/2)q`, `ηc=(j+1/2)q`. The exact cell-average formula is

```text
b = sin(π q)/(π q)
mean(t) = 1 + b · sin(2π(ξc − (aₓ − s aᵧ)t))
            + (b/2) · cos(2π(ηc − aᵧt)).
```

The inverse shear maps each physical parallelogram to a logical square with unit Jacobian.
Integrating the two modes over their separate logical intervals yields the sinc factor.
The native code evaluates this closed form in binary64. It avoids substituting the
point value at the centroid for the cell average.

Run `N = 16,32,64,128`, with shears `0` and `1/2`, `T = 1/2`,
`C = 1/4`, and SSPRK3 for first order, unlimited MUSCL and limited MUSCL.
Record `L¹ = Σₖ volumeₖ |Uₖ − meanₖ|` and `L∞ = maxₖ |Uₖ − meanₖ|`,
and report the observed `log(e_N/e_{2N})/log(h_N/h_{2N})` for each norm with
the accepted edge scale `h_N = q√(1+s²)`. Compare only within the same mesh family,
method and integrator. Record the observed orders, including any loss at extrema,
without making a numerical rate a theorem or a fixed pass condition.
Use structured run output with mode, timestep policy, geometry and provenance,
and reuse the existing VTK exporter and convergence reporting tools where applicable.
Add a smaller native regression for option validation, finite outputs and correct reference
means and final time. Preserve the existing fixture regressions.

Formal scope ends with the exact-real indexed kernel and SSP correspondence.
Native binary64 error bounds, PDE convergence and stability, updated-mean maximum principles,
Euler MUSCL, other scalar fluxes and general boundary policies require separate work.
