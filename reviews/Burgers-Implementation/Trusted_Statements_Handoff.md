# Trusted Burgers statements: scientific review handoff

Agent assessment of the frozen statements on merged develop
`a8f77fb30da85a28ec4d7db599d4c5ed04c8f147`. Review order follows dependencies. The
[implementation acceptance](Review.md) at `4c77f6e145f1f5d8cdd812a02dce2e7324d179c0`
is a separate, owner-authorized decision. A human/external scientific verdict on the trusted statements is pending.

## B0 — flux, assembly, and update

| Trusted statement | Independent mathematical check and scope |
| --- | --- |
| RusanovConsistency | At equal states the dissipative jump is zero and the centered physical flux is exactly (u^2/2). The selected speed is `max(abs(left), abs(right))`, the maximum absolute Burgers characteristic speed on the interval. |
| PeriodicConservation | For any finite successor equivalence, the predecessor-indexed copy of the same face array has the same sum. The outgoing-minus-incoming sign and common width give telescoping. Multiple cycles or self-successors are harmless. This does not grant unweighted conservation on variable-width cells. |
| ConstantRhs | Equal data give identical face values, even before using consistency. Keeping consistency matches the physical-flux interpretation. Lean's total division also makes the zero RHS true at zero width; no valid zero-width discretization is asserted. |
| ForwardEulerSum | A zero summed RHS is precisely the input used by linearity of the sum. Neither a CFL condition nor a flux hypothesis is needed. |

B0-S has no extra trusted entry by the recorded implementation decision. Its concrete periodic indexing is tested
by `grid_next`, `grid_prev`, `step_apply` and a three-cell control. [B0 proof map](../../references/Burgers-B0.md).

## B1 and B2 — incremental stability, then SSP

| Trusted statement | Independent mathematical check and scope |
| --- | --- |
| B1 RusanovMonotone | On each sector where the active endpoint and its sign are fixed, differentiation gives the first argument nondecreasing and second nonincreasing. Continuity joins the sectors. This is the specific Burgers endpoint-speed flux. |
| B1 HartenTotalVariation | For jumps `Δ_i = u_next − u_i`, the new jump uses `(1−C_i−D_i)Δ_i + C_next Δ_next + D_prev Δ_prev`. Triangle inequality and finite reindexing give TVD when each coefficient is nonnegative. |
| B1 IncrementalBounds | The updated cell is a convex combination of its old value and neighboring values, with central weight `1−C_i−D_prev`. This uses a cell condition distinct from the jump condition. |
| B1 RusanovTotalVariation, RusanovBounds | The Burgers incremental coefficients are `dt/(2 dx) (a_i−u_i)` and `dt/(2 dx) (a_i+u_i)`. Their same-face sum gives the TVD condition `dt a_i ≤ dx`. The staggered bound follows from the sufficient `2 dt a_i ≤ dx` at both faces. Positive width and nonnegative time have the intended physical roles. |
| B2 SSPRK2Convex, SSPRK3Convex | The `1/2,1/2` and `3/4,1/4;1/3,2/3` combinations preserve a convex invariant set and a convex functional when the Forward Euler map does both on the set. This is an SSP implication, with no order or general ODE theorem. |
| B2 EulerMultiStep, SSPRK2MultiStep, SSPRK3MultiStep | The preserved interval bounds future interface speeds by `A=max(abs(m),abs(M))`; the common sufficient `2 dt A ≤ dx` therefore applies to every stage. Periodic TV is convex in the states. |
| B2 SSPRK2Conservation, SSPRK3Conservation | All Euler stages preserve the same linear sum, and the combinations have total weight one. The width assumption is nonzero, with no CFL or bounds hypothesis. |

The incremental and stage conditions match the mathematical mechanisms in [Harten's TVD paper](https://www.sciencedirect.com/science/article/pii/0021999183901365)
and [Gottlieb, Shu and Tadmor's SSP paper](https://drum.lib.umd.edu/items/78e24b83-01d8-4e55-935e-dc8bacaf910c/full).
The constants above refer to the scoped updates and follow from their coefficients.

## B3 and B3b — MUSCL and limiters

| Trusted statement | Independent mathematical check and scope |
| --- | --- |
| B3 MinmodProperties | Same-sign inputs select the smaller magnitude with that sign; opposite-sign or zero inputs give zero. The two sign products and magnitude bounds describe exactly what the stability argument uses. |
| B3 RusanovLipschitz | On the box of radius A the Burgers physical-flux derivative is bounded by A, the speed is bounded by A and is 1-Lipschitz in each argument, and a jump has magnitude at most 2A. Splitting the flux difference gives `A/2 + A/2 + A = 2A` in each argument. |
| B3 MusclEulerMultiStep, MusclSSPRK2MultiStep, MusclSSPRK3MultiStep | The traces are cell means plus/minus half the minmod slope. The sign and slope bounds keep each trace within the local interval. The difference between adjacent traces is controlled by `1+1/2` times the relevant mean jump. With directional Lipschitz constants 2A, the common sufficient coefficient bound is `6 dt A ≤ dx`. The generic iteration predicate is instantiated only with the named methods. |
| B3 MusclEulerConservation, MusclSSPRK2Conservation, MusclSSPRK3Conservation | One reconstructed face value is shared, so the width-scaled differences telescope independently of CFL. The SSP statements apply the same sum reasoning as B2. |
| B3b LimiterFactorForms, LimiterBounds | The factor is relative to the central slope; its bound is 1 for minmod, MC, van Leer and van Albada, and 4/3 for superbee. The separate two-difference bounds are respectively 1, 2, 2, 5/4 and 2 for minmod, MC, van Leer, van Albada and superbee. These bound different quantities. Opposite signs give zero, including the zero-central-slope case. |
| B3b MusclEulerBoundedMultiStep, MusclSSPRK2BoundedMultiStep, MusclSSPRK3BoundedMultiStep | The signed slope certificate and `θ ≤ 2` keep half-slopes inside neighboring mean jumps. Adjacent reconstructed jumps are controlled by `1+θ/2`; multiplying by the two directional (2A) bounds gives the common sufficient `(4+2θ) dt A ≤ dx`. Scope is fixed uniform scalar Burgers. |
| B3b UnlimitedOvershoot | For the four-cell step data, central slopes are `(-1/2,1/2,1/2,-1/2)`. The outgoing and incoming flux at cell 3 are `11/32` and `25/32`; the update at dt=1/10 is `167/160` despite the nominal inequality. The unlimited slope lacks the certificate. |

## B4 — semidiscrete square entropy

| Trusted statement | Independent mathematical check and scope |
| --- | --- |
| EntropyConservativeFluxProperties | With entropy (u^2/2) the variable is (u) and the potential is (u^3/6). The cubic difference divided by the jump is `(a²+ab+b²)/6`, extending to the physical flux at equal states. |
| RusanovEntropyStable | The two-point entropy deficit equals `(b−a)² ((b−a)/12 − max(abs(a),abs(b))/2)`, which is nonpositive since `b−a ≤ 2 max(abs(a),abs(b))`. No timestep enters. |
| CellEntropyInequality | The entropy flux uses the average entropy variable times the face flux minus the average potential. Apply the interface inequality at the incoming and outgoing faces with positive common width. The generic form assumes only the algebraic face inequality. Its physical entropy interpretation needs the stated entropy variable and potential. |
| EntropyProductionNonpos, RusanovEnergyProduction | Summing the numerical entropy flux differences cancels by the same periodic permutation as B0. The Burgers specialization tests the square entropy derivative. This is a semidiscrete production statement. |

The face condition follows the potential-jump convention in [Tadmor's entropy-stability paper](https://drum.lib.umd.edu/items/44848b11-583d-4585-b74e-4e23afd53f5c).
There is no fully discrete or reconstructed entropy claim.

## E0, E0b and E0c — exact-real arrays

| Trusted statement | Independent mathematical check and scope |
| --- | --- |
| E0 RealScalarIsStandard, KernelFluxIsRusanov | The instantiated operations and SSP weights are the named real operations and rational numbers. Substituting them gives the B0 Rusanov flux. The reals, rather than any machine rounding implementation, are the domain. |
| E0 EulerStepRefines, SSPRK3StepRefines, SSPRK3RunRefines | `Represents` fixes length and every entry of the positive-length periodic field. The kernel visits the same neighbor faces as the cell formula; both implement the named SSP stages and repetition order. Algebraic correspondence is independent of the physical CFL and width hypotheses. |
| E0 SumDiagnostic, TotalVariationDiagnostic | The first is the ordinary finite cell sum, including the empty sum. The second counts the periodic jump from the last cell back to the first and is stated for positive length. Neither is a norm error or machine roundoff bound. |
| E0 SSPRK3RunBounds, SSPRK3RunSum, SSPRK3RunTotalVariation | Bounds and TVD inherit B2's uniform first-order CFL. Conservation needs nonzero width only. Empty arrays satisfy the pointwise bound vacuously and have zero sum and TV. |
| E0b KernelMinmodIsMinmod, MusclEulerStepRefines, MusclSSPRK3StepRefines, MusclSSPRK3RunRefines | The slope is the B3 signed minmod on backward/forward differences. Exact-real representation fixes length, periodic indexing and every SSP stage, including the limiter recomputed on stage data. |
| E0b MusclSSPRK3RunBounds, MusclSSPRK3RunSum, MusclSSPRK3RunTotalVariation | The minmod bound and TV assertions have the B3 `6 dt A ≤ dx` condition; the sum follows from periodic cancellation and unit SSP weights. E0b-X (former CLI entry) was superseded by E0c-X; neither is a trusted mathematical statement. |
| E0c RealSignIsStandard, KernelSlopeIsLimiter | The strict sign test excludes zero. The six direct formulas agree with B3/B3b, including the same-sign branch for the rational limiters and the unrestricted central slope for `none`. |
| E0c LimiterEulerStepRefines, LimiterSSPRK3StepRefines, LimiterSSPRK3RunRefines, LimiterSSPRK3RunSum | All six choices refine their own named real method. Shared-face sum conservation includes `none` and needs nonzero width only. |
| E0c LimiterSSPRK3RunBounds, LimiterSSPRK3RunTotalVariation | Explicit exclusion of `none` and per-limiter `θ` give exactly the B3b sufficient CFL. No WENO, variable-width or Float stability is implied. |

## Binding checks and disposition

Compared the propositions before consulting bridge proofs. The nine result maps list 60 trusted bindings.
Checked the SHA-256 of each trusted statement and challenge file, module names and exact correspondence between
each map's statement/bridge name, its exported challenge theorem annotation, and its comparator configuration.
The maps and existing verifier record the fully elaborated theorem-type pins. The comparator and verifier are
evidence of binding and proof checking only.

**Mandatory findings from the agent assessment:** none. **Non-blocking:** when presenting theorems to readers,
retain the distinction between B1's staggered cell and face CFLs, B4's semidiscrete scope, and E0c's exact-real
kernel stability. **Independent external reviewer conclusion:** pending human scientific review. The trusted
statements and result bindings remain unchanged.
