# Scientific review of trusted Burgers statements

Reviewed stack base: `1275244f5d3cd2b0dc5ae7684245c61880eb135b` (B2 head)  
Underlying merged trusted-statement baseline: `2a9fd68045d61b387dee853a3077cc56662ff6ea`  
Primary handoff: `reviews/Burgers-Implementation/Trusted_Statements_Handoff.md`

Review order: B0 -> B1 -> B2 -> B3 -> B3b -> B4 -> E0 -> E0b -> E0c.

This is an independent scientific/mathematical assessment of the trusted statements and their stated
numerical-method interpretation. It is **not** human approval. Lean compilation, comparator success, CI and
implementation review are supporting evidence only and were not used as substitutes for checking the statements.

## Overall scientific verdict

**PASS, with no mandatory statement correction identified.**

The trusted statements are mathematically coherent, scoped consistently with the intended numerical methods,
and do not overclaim convergence, sharp CFL constants, fully discrete entropy stability, reconstructed-Euler
positivity, or native machine-arithmetic correctness.

The repository must nevertheless continue to mark **human/domain-owner scientific approval as pending** until an
actual human/domain expert signs off on the checklist at the end of this document.

## B0 — flux, conservation and Forward Euler

### Accepted scientific assessment

- **RusanovConsistency:** correct. At equal states the jump term vanishes and the flux reduces to the Burgers
  physical flux `u^2/2`.
- **PeriodicConservation:** correct for the stated periodic permutation model and common cell width. The proof
  mechanism is telescoping/reindexing of one shared face flux. It does not imply unweighted conservation for
  variable-width meshes.
- **ConstantRhs:** correct. Equal states produce equal face fluxes and hence zero flux difference. Lean's total
  division at zero width is a logical artifact, not a physical claim that zero-width meshes are valid.
- **ForwardEulerSum:** correct. It is a linear conservation transfer from zero summed semidiscrete RHS and needs
  no CFL condition.

### Scope judgment

The trusted boundary is justified. No broader stability or accuracy statement is hidden in B0.

## B1 — monotonicity, Harten form, bounds and TVD

### Accepted scientific assessment

- **RusanovMonotone:** the stated monotonicity directions are correct for the Burgers Rusanov flux with
  `max(|u_L|,|u_R|)` speed.
- **HartenTotalVariation:** the jump update has the standard nonnegative-coefficient form, and the stated
  interface coefficient condition is sufficient for TVD under periodic reindexing.
- **IncrementalBounds:** the cell update is a convex combination under the stated cell coefficient condition.
- **RusanovTotalVariation / RusanovBounds:** the derived coefficients and the sufficient CFL conditions are
  mathematically correct for the frozen statements.

### Scope judgment

The CFL constants are sufficient, not asserted sharp. The distinction between the face condition used by the TVD
argument and the staggered cell condition used by the bound argument must remain visible in documentation.

The interpretation is consistent with Harten's classical incremental/TVD framework. No convergence theorem is
implied.

## B2 — SSPRK2/SSPRK3 and multistep transfer

### Accepted scientific assessment

- **SSPRK2Convex / SSPRK3Convex:** correct SSP consequences of writing the named methods as convex combinations
  of Forward Euler stages.
- **EulerMultiStep / SSPRK2MultiStep / SSPRK3MultiStep:** correct under the stated invariant interval and the
  common sufficient CFL based on `A = max(|m|,|M|)`.
- **SSPRK2Conservation / SSPRK3Conservation:** correct because each Forward Euler stage preserves the same linear
  sum and the convex-combination coefficients sum to one.

### Scope judgment

These are SSP/invariant-set and TVD transfers for the specific methods. They do not assert formal order of
accuracy or a general ODE theorem beyond the frozen operators.

The interpretation is consistent with the standard SSP framework of Gottlieb, Shu and Tadmor.

## B3 — minmod MUSCL

### Accepted scientific assessment

- **MinmodProperties:** correct sign and magnitude characterization of the standard minmod limiter.
- **RusanovLipschitz:** the two directional Lipschitz estimates with constant `2A` are valid on the stated box.
- **MusclEulerMultiStep / MusclSSPRK2MultiStep / MusclSSPRK3MultiStep:** the minmod trace bounds and flux
  Lipschitz estimate justify the frozen sufficient `6 dt A <= dx` condition.
- **MusclEulerConservation / MusclSSPRK2Conservation / MusclSSPRK3Conservation:** correct because a common
  oriented reconstructed face flux is shared by adjacent cells.

### Scope judgment

The theorem is about the named uniform scalar Burgers MUSCL method. The CFL is sufficient, not claimed sharp.
No second-order accuracy theorem follows merely from the reconstruction form.

## B3b — limiter family

### Accepted scientific assessment

- **LimiterFactorForms / LimiterBounds:** the frozen constants are valid for the implemented minmod, MC,
  superbee, van Leer and clipped van Albada definitions.
- **MusclEulerBoundedMultiStep / MusclSSPRK2BoundedMultiStep / MusclSSPRK3BoundedMultiStep:** the
  `theta <= 2` reconstruction certificate and the sufficient `(4+2 theta) dt A <= dx` condition are
  mathematically coherent.
- **UnlimitedOvershoot:** the counterexample correctly demonstrates that the unlimited slope lacks the bounded
  reconstruction certificate and can overshoot despite the nominal step-size condition.

### Scope judgment

The repository correctly avoids calling the unlimited reconstruction "Fromm" in the trusted statement.
The van Albada implementation is the clipped variant frozen by the contract. The bounds are sufficient and not all
constants are sharp.

## B4 — semidiscrete square entropy

### Accepted scientific assessment

- **EntropyConservativeFluxProperties:** correct for square entropy `eta=u^2/2`, entropy variable `v=u`,
  physical entropy flux `q=u^3/3`, and potential `psi=u^3/6`.
- **RusanovEntropyStable:** the two-point entropy inequality has the correct sign and is valid for the frozen
  Rusanov flux.
- **CellEntropyInequality:** the numerical entropy-flux construction and incoming/outgoing sign convention are
  correct for the semidiscrete operator with positive width.
- **EntropyProductionNonpos / RusanovEnergyProduction:** periodic summation cancels the entropy-flux differences,
  giving nonpositive semidiscrete square-entropy production.

### Scope judgment

This is a **semidiscrete** entropy result. The chain-rule interpretation is mathematical background, not a
formalized fully discrete entropy theorem. No MUSCL entropy stability, other entropy pair, or convergence statement
is implied.

The sign convention is consistent with Tadmor's entropy-potential formulation.

## E0 — exact-real array execution

### Accepted scientific assessment

- **RealScalarIsStandard / KernelFluxIsRusanov:** correct exact-real identification of the kernel arithmetic and
  flux.
- **EulerStepRefines / SSPRK3StepRefines / SSPRK3RunRefines:** correct correspondence claims between arrays over
  `Real` and the mathematical periodic operators, including stage order and periodic indexing.
- **SumDiagnostic / TotalVariationDiagnostic:** correctly identify the diagnostics represented by the array
  routines.
- **SSPRK3RunBounds / SSPRK3RunSum / SSPRK3RunTotalVariation:** valid transfer of the accepted exact-real B2
  results under their hypotheses.

### Scope judgment

No statement here certifies native `Float`/binary64 execution or roundoff. The exact-real/native distinction is
scientifically essential and correctly stated.

## E0b — exact-real minmod MUSCL arrays

### Accepted scientific assessment

- **KernelMinmodIsMinmod:** correct equality with the standard real minmod definition.
- **MusclEulerStepRefines / MusclSSPRK3StepRefines / MusclSSPRK3RunRefines:** correct reconstruction and SSP
  correspondence, including recomputation of the limiter on stage data.
- **MusclSSPRK3RunBounds / MusclSSPRK3RunSum / MusclSSPRK3RunTotalVariation:** correctly inherit the B3
  hypotheses and sufficient CFL.

### Scope judgment

The statements are exact-real refinement/stability transfers only. They do not prove floating-point stability or
second-order convergence.

## E0c — exact-real limiter-family arrays

### Accepted scientific assessment

- **RealSignIsStandard / KernelSlopeIsLimiter:** correct exact-real identification of the sign test and each
  implemented limiter.
- **LimiterEulerStepRefines / LimiterSSPRK3StepRefines / LimiterSSPRK3RunRefines / LimiterSSPRK3RunSum:**
  correct exact-real correspondence and conservation claims for all six limiter choices.
- **LimiterSSPRK3RunBounds / LimiterSSPRK3RunTotalVariation:** correctly exclude `none` and specialize the B3b
  `theta` bounds.

### Scope judgment

No WENO, variable-width, native-float or machine-error claim is present. This is the correct trusted boundary.

## Mandatory corrections

None.

No trusted statement was found to be mathematically false, materially overbroad, or mismatched with the intended
scheme at the reviewed baseline.

## Non-blocking suggestions

- Preserve B1's distinction between face-TVD and cell-bound CFL conditions.
- Keep every B3/B3b CFL described as a sufficient certified condition unless a sharpness theorem is separately
  proved.
- Keep B4 labeled semidiscrete in all generated capability descriptions.
- Keep E0/E0b/E0c labeled exact-real and separate from E1/native binary64.
- When adding future accuracy or convergence results, freeze them as new claims rather than inferring them from
  polynomial exactness, TVD, or refinement.

## Human/domain-owner decisions still required

The reviewer producing this file is not a human and cannot create a human-approval record. Before the repository
may claim **human scientific approval** of the trusted Burgers boundary, a human/domain expert should explicitly
confirm the following revision-pinned checklist:

1. **B0:** the Rusanov physical interpretation and the periodic conservation scope are the intended baseline.
2. **B1:** the sufficient CFL constants and the distinction between face and cell conditions are acceptable as
   stated, without any implication of sharpness.
3. **B2:** the SSP interpretation is intended to be limited to the named convex-invariant/TVD transfers.
4. **B3/B3b:** the chosen limiter definitions, clipped van Albada convention, reconstruction interpretation and
   sufficient CFL constants match the intended numerical method.
5. **B4:** the entropy pair, entropy-potential sign convention and semidiscrete-only scope match the intended
   scientific claim.
6. **E0/E0b/E0c:** exact-real execution/refinement is intentionally separate from native binary64 behavior and
   no machine-arithmetic claim is being accepted here.
7. **Literature representation:** Harten is being used for the incremental/TVD mechanism, Gottlieb-Shu-Tadmor
   for SSP convex-combination transfer, Jiang-Shu only where WENO is discussed elsewhere, and Tadmor for the
   semidiscrete entropy-potential convention; none of these citations is presented as proving the repository's
   exact frozen constants or implementation correspondence by authority alone.

Until that checklist is signed by a real human/domain owner, status should read:

**Scientific assessment: PASS. Human/domain-owner scientific approval: AWAITING DECISION.**

## Independent scientific reviewer conclusion

The 60 trusted bindings summarized by the existing statement-by-statement handoff are scientifically defensible
within their frozen hypotheses and numerical-method interpretation. I found no mandatory mathematical correction.
The trusted boundary is appropriately conservative: it separates sufficient stability conditions from sharpness,
semidiscrete entropy from fully discrete entropy, exact-real refinement from machine arithmetic, and implementation
verification from scientific truth.

This file must not be cited as "human approval".
