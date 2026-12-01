# Periodic scalar MUSCL proof map

The [frozen contract](../specifications/MD-muscl-proposal.md) specifies the Barth–Jespersen
cellwise limiter with a cardinal stencil. The center and four neighbor means define its bounds.
The four ordered incidences provide separate offsets on both sides of each periodic direction.
The accepted [LR seam API](MD-linear-reconstruction-amendment-1.md) provides the gradient
and trace evaluation.

| Claim | Proof route |
| --- | --- |
| MD-MUSCL-F | Each sign-dependent ratio is nonnegative because the interval contains the center value. Taking the minimum of the four capped candidates gives a factor between zero and one. |
| MD-MUSCL-B | The factor is at most the candidate from every incidence. Multiplication by a negative deviation reverses the inequality, while the other endpoint follows from the sign of the increment. The periodic incidence table provides both ordered face bounds. |
| MD-MUSCL-Z | A zero supplied factor gives zero gradients in the LR evaluator. The shared scalar upwind flux then reduces to the first-order transfer, residual and update. |
| MD-MUSCL-K | Equal samples recover zero gradients and unit factors. The equal-state flux and periodic geometric closure give zero residual, so Forward Euler leaves the field constant. |
| MD-MUSCL-C | One oriented transfer per face goes through the accepted conservative assembly. Global cancellation and the positive cell volumes give the weighted balance. |
| MD-MUSCL-R | LR-A1 transports the recovered gradient. The ordered incidence view preserves the local extrema and offsets, so the factor commutes with the cell equivalence. LR-A1 and FG transport the traces, flux, residual and updated mean. |
| MD-MUSCL-A | The interval pulled back through the recovered gradient's dot product is convex and contains zero and the four lifted neighbor displacements. The midpoint identity puts each offset in this hull. Canonical affine samples on nonwrapping cardinal stencils therefore leave the factor at one and give the common affine midpoint value. |

The [Lean replay](../benchmarks/ReviewCases/PeriodicScalarMUSCL.lean) checks the factors,
seam traces and mixed-sign transfers, limited and first-order updated means, relabeling and reversal.
It also checks affine and constant data on both mesh variants against the
[independent rational oracle](../benchmarks/ReviewCases/md_muscl_oracle.py).
See the [bound results](../specifications/MD-muscl-results.json) and
[freeze record](../reviews/MD-MUSCL/Contract_Freeze.md). Independent implementation acceptance is pending.
The local bounds concern traces. Executable refinement, SSP and machine arithmetic have separate scopes.
