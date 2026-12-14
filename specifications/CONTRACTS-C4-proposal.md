# CONTRACTS C4 · Periodic scalar advection–diffusion

**Decision requested.** Freeze the exact-real Forward Euler contract for a
concrete scalar advection–diffusion model with a prescribed source. The
baseline is `develop` at `7570d34f2f74d96f8a99807d0dff8e6f238e00f3` after
the [C1g geometry acceptance](../reviews/CONTRACTS/C1g-Acceptance.md).
This is the first family-B case in the [CONTRACTS proposal](CONTRACTS-proposal.md#7-composable-residual-c4-and-entropy-c5).
The [result map](CONTRACTS-C4-results.json) states the three claims awaiting
independent scope review.

## Principles compliance

Use the existing periodic mesh and cell index, first-order cell traces, signed
scatter, mass action and Forward Euler update. The new scalar transfer adds
a centered diffusive face contribution to the existing signed upwind
advection transfer. The new residual subtracts the cell-integrated source
from the assembled face residual. Supply the combined transfer to `fvResidual`. Pass the residual function `(time, u) ↦ fvResidual … time u − h · s(time, ·)` to `fvOperator`. The current `SemiDiscrete` interface carries that residual. The proof exposes the three terms
through an additive equality. This limits the design change to one concrete
diffusive transfer and its source binding.

This applies [principles 3–10, 16 and 17](../roadmap/PRINCIPLES.md) to a common
geometry, a single face traversal and a convex update under one timestep
condition. It uses [sequencing §§3–7 and 9–12](../roadmap/SEQUENCING.md) to place
the new diffusion law in the numerical transfer layer and the source in the
residual. Principles 1, 2, 11, 14, 15 and 18 govern the statement review,
the exact-real claim and any subsequent machine qualification.

## Claims and hypotheses

Let `n > 0` cells of width `h > 0` tile a periodic line. Face `i` has unit
area, owner `i`, and neighbor `i+1` modulo `n`. The represented equation
is `∂ₜu + ∂ₓ(a u − κ ∂ₓu) = s`, for constant signed velocity `a` and
constant diffusivity `κ ≥ 0`. The prescribed value `s(t,i)` is a source
rate per unit cell measure, sampled at the beginning of the FE step.
For old cell means `l` and `r` adjacent to a face, set

```text
C(l,r) = a * (if 0 ≤ a then l else r)
D(l,r) = -(κ * ((r - l) / h))
F(l,r) = C(l,r) + D(l,r)
R_i    = scatter(F)_i - h * s(t,i)
U'_i   = U_i - (dt / h) * R_i
```

The left and right terms use the same oriented face value. A self-face for
a singleton has both incidences on its one cell. Two cells have two distinct
oriented faces even when they share the same two cells. The implementation
uses the shared scatter for both cases.

| Claim | Exact-real statement |
| --- | --- |
| **C4-RESIDUAL** | The actual step assembled from the shared first-order traces and the canonical `advanceFV` is the displayed update, with the cell-integrated source subtracted in the residual function supplied to `fvOperator`. The scattered combined transfer equals the sum of the separately scattered convective and diffusive transfers. Each scatter equals the outgoing oriented face amount minus the incoming amount at that cell. For the residual and step identity take any real `a`, `κ`, `dt` and source, with `h > 0`. |
| **C4-BALANCE** | Each convective and diffusive scatter sums to zero over the periodic cells. For the actual FE step, `Σᵢ h U'_i = Σᵢ h U_i + dt Σᵢ h s(t,i)`. This holds for any real `a`, `κ`, `dt` and source, with `h > 0`. The boundary contribution is zero on this mesh. |
| **C4-CFL** | For `κ ≥ 0`, `dt ≥ 0`, `h > 0` and `dt (abs(a)/h + 2κ/h²) ≤ 1`, the source-free part of the actual step is a convex combination. The weights on `U_{i−1}` and `U_{i+1}` are `(dt/h)(max(a,0)+κ/h)` and `(dt/h)(max(-a,0)+κ/h)`. All indices are modulo `n`. Add the coefficients of any coincident cells. In particular both neighbors coincide for `n = 2`, and both also coincide with the center for `n = 1`. The center weight is one minus the two neighbor coefficients. Each is nonnegative, including at the CFL endpoint. The actual step adds `dt s(t,i)`. If `m ≤ U_i ≤ M` and `s_min ≤ s(t,i) ≤ s_max` for all cells, then `m + dt s_min ≤ U'_i ≤ M + dt s_max`. A zero source recovers invariant intervals. |

Tagged boundaries, nonuniform widths, variable diffusivity, gradients beyond
two-point differences, implicit and SSP stages, entropy and discretization
error have their own theorem scopes.

## Executable crosswalk and pins

Reuse [Periodic1D.mesh, cellIndex and lift](../CFDLean/Exec/FV/Periodic1D.lean),
[firstOrder](../CFDLean/Exec/FV/Kernel.lean), the
[advection model](../CFDLean/Exec/FV/Instances/Advection.lean), and the
existing `FV.upwind` with unit area. Compose the diffusive contribution
at the face. Invoke `fvResidual` once for the combined transfer and
`advanceFV` once on the operator returned by `fvOperator`. Its residual function subtracts the source exactly once.
Use `scatter_eq_gather` and `sum_scatter` from
[PeriodicRefinement](../CFDLean/Exec/FV/PeriodicRefinement.lean) for the
cellwise split and cancellation. The exact proof may distribute the
scatter and rearrange the arithmetic.

Instantiate the same arithmetic-polymorphic step at rationals for the
reference fixture, using an equality to its real instance. The existing
advection entry points, historical profiles, checksums and driver bindings
remain the comparison and preservation baseline. A driver amendment would
need its own reviewed scope.

A later one-step binary64 freeze should bind the same operation order:
subtract traces, divide by the actual width, multiply by diffusivity and
negate, add the convective transfer, scatter in the ordered face list,
subtract `h * s`, divide `dt` by `h`, scale the residual and subtract
from the prior state. The signed upwind decision must agree with the
decoded velocity. A bounded dyadic implementation can reuse the
[primitive enclosure relations](../CFDLean/Exec/E1/DyadicRelation.lean) with
a positive decoded width, explicit resource and failure rules, and observed
output words. Its quantitative target is a one-step componentwise error
bound against this exact discrete step. Machine qualification and any
trajectory certificate require statement and native replay evidence at their
own reviewed revisions.

## Acceptance checks

1. Prove the statements through the actual shared operator. Bind the
   control values through that operator with exact rational arithmetic.
   Compare against the independent
   [fraction oracle](../benchmarks/ReviewCases/c4_periodic_transport_oracle.py),
   which evaluates the convex-weight stencil and checks the integrated
   balance.
2. With `h=1/2`, `a=1/2`, `κ=1/8`, `U=(1,0,0)` and `dt=1/2`,
   the two noncentral weights are `3/4` and `1/4`. Check the endpoint
   output `(0,3/4,1/4)`, and check that reversing the velocity gives
   `(0,1/4,3/4)`. With source `(1/2,−1/4,0)`, the output is
   `(1/4,5/8,1/4)` and its total amount is `9/16`, an increase of `1/16`.
3. With the same unsigned rates and `dt=3/4`, both individual CFL numbers
   are `3/4`. Their sum is `3/2` and the same impulse produces
   `(−1/2,9/8,3/8)`. This rejects the rule that two individually
   sufficient restrictions guarantee the combined invariant interval.
   Exercise pure convection, pure diffusion, a singleton with a source,
   a two-cell periodic mesh and the zero timestep.
4. Check the Lean axiom audit and the existing periodic paths in
   Integration CI. At the proposal commit, review the statement hypotheses,
   controls and both no-copy checks (reuse shared update and refinement on the native and exact paths, and audit the dependency closure against the shared arithmetic and dispatch) in
   [CONTRIBUTING](../CONTRIBUTING.md#milestone-workflow). The implementation
   sequence is one PR for residual and balance and one PR for CFL and
   controls. Request one independent implementation review on their combined
   `develop` revision with the exact statement bindings and CI evidence.
