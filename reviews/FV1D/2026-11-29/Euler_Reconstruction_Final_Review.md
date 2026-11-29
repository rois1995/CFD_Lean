# Final independent implementation review — FVT and reconstructed Euler

Reviewed stack base: `a5daaccebba3d81d906c359d907bdbc2e5e2aa77` (B1 head)  
Underlying merged implementation baseline: `2a9fd68045d61b387dee853a3077cc56662ff6ea`  
Frozen FVT scope: `reviews/FV1D/Uniform_Euler_Trace_Freeze.md`  
Amended reconstructed-Euler scope: `specifications/FV1D-WENO-reconstruction-proposal.md`

This review covers FVT-A/M/R/K and reconstructed-Euler E-T/E-F/E-A/E-P/E-D/E-R. It is an
implementation/scientific-scope correspondence review, not a binary64 certification and not a proof of
general fully discrete positivity.

## Findings

### Variables and trace semantics

The production reconstruction acts componentwise on the conservative variables
`(density, x-momentum density, total energy density)`. MUSCL uses minmod on geometry-scaled neighboring
differences; WENO reconstructs each conservative component independently with its own smoothness indicators.

Cell-owned endpoint semantics are consistent throughout. `eulerCell` returns the selected left and right
endpoints of one owning cell. `reconstructedStep` forms oriented face `i` from the **right** endpoint of
cell `i` and the **left** endpoint of its successor, evaluates one Rusanov flux, and reuses that face flux in
both adjacent balances.

The exact-real refinement theorem `eulerCell_refines` matches those native cell-owned endpoints to the
mathematical MUSCL or graded-WENO reconstruction with the same ownership and paired fallback.
`eulerReconstructedStep_refines` then identifies the complete native real-valued Forward Euler update with
the oriented mathematical reconstruction step.

### Paired admissibility fallback

The validity predicate is strict density and pressure positivity. `selectEulerPair` accepts the raw pair only
when **both** endpoints are valid; otherwise both endpoints are replaced by the parent mean. Therefore an
admissible mean yields two admissible selected endpoints, and an admissible raw pair is retained exactly.

The frozen FVT counterexample is meaningful: componentwise minmod can produce one negative-pressure raw trace
even from admissible neighboring means. The control therefore distinguishes paired fallback from an unsafe
"accept each component/side independently" implementation.

For uniform FVT, `pair_sum` proves that the selected pair sums componentwise to twice the parent mean. This
holds both on retained raw traces and on fallback. For graded WENO no endpoint-average-equals-mean claim is made;
the amended scope explicitly excludes such a statement.

### Density/pressure and M1 correspondence

`positiveState_iff_m1` and `admissible_iff_m1` identify the exact-real executable density/pressure tests with
the existing M1 conservative-state admissibility predicate. The strictness of the inequalities is preserved.
No density or pressure floor is introduced.

### Rusanov face speed

The reconstructed driver computes the speed from the selected face states actually passed to the flux.
The exact-real model uses
`max (|m_L/rho_L| + sqrt(gamma p_L/rho_L)) (|m_R/rho_R| + sqrt(gamma p_R/rho_R))`,
matching the accepted 1D Euler Rusanov endpoint-speed policy. The first-order path remains separate and uses
its accepted cell-mean speed policy.

### Timestep and exceptional controls

For reconstructed Euler, the driver forms all reconstructed face pairs, evaluates the selected-face Rusanov
speeds, and applies the frozen rule
`min(remaining, 0.4 * minWidth / fastest)` when the maximum speed is positive, with `remaining` when it is
zero. `reconstructedEulerDt?` rejects a negative or non-finite face speed. The driver separately rejects a
non-finite timestep and any timestep for which `t + dt <= t`.

The controls exercise zero speed, positive reconstructed speeds, NaN and infinity, and the black-box replay
checks the frozen step counts and final state matrix.

### First-order parity and conservation

The accepted first-order Euler route is not rewritten by the reconstruction path. The regression matrix exercises
first order, minmod and WENO on implicit uniform, explicit uniform and graded meshes, including width-weighted
conservation of all three stored components and parity of implicit/explicit uniform meshes within the frozen
binary64 regression tolerances.

The exact-real reconstruction step itself is conservative by construction because every oriented face flux is
shared. The executable regressions are numerical controls; they do not replace the exact-real correspondence
theorems.

### Positivity boundary

The implementation proves admissibility of **selected face traces**, not positivity of the subsequently updated
cell means for the reconstructed method. After each native update the driver explicitly checks every new mean and
aborts if any state is non-finite or inadmissible.

This runtime rejection is a safety/control mechanism. It must not be described as a theorem that reconstructed
Forward Euler or reconstructed SSP stages preserve positivity. The separate first-order FVP result remains the
only accepted cell-mean positivity theorem in this 1D Euler line unless a new reconstructed-positivity contract
is proposed and proved.

## Deliberately bad controls

The raw-trace controls correctly include cases where an admissible parent has an inadmissible raw reconstructed
endpoint. The paired-fallback checks confirm that this bad raw pair is not propagated to the face. These are
appropriate negative controls for the frozen scope.

## Mandatory changes

None.

No defect was found in variable choice, trace ownership, paired fallback, strict admissibility test, face-speed
selection, timestep policy, first-order parity, conservation assembly, or theorem/result binding.

## Non-blocking suggestions

- Keep the phrase "runtime admissibility rejection" distinct from "positivity preservation" in all user-facing
  documentation.
- If reconstructed cell-mean positivity is pursued later, freeze a separate theorem with an explicit CFL and
  reconstruction-dependent hypothesis rather than extending FVT/E informally.
- Preserve the distinction between exact-real correspondence and the E-R binary64 regression tolerances.

## Scope-pinned independent implementation verdict

**PASS / ACCEPT IMPLEMENTATION for FVT-A/M/R/K and E-T/E-F/E-A/E-P/E-D/E-R on the reviewed
implementation baseline `2a9fd68045d61b387dee853a3077cc56662ff6ea`, with this review stacked on B1
`a5daaccebba3d81d906c359d907bdbc2e5e2aa77`.**

The implementation matches the frozen/amended scientific scope. This verdict does **not** assert a general
positivity theorem for reconstructed updated cell means and does not modify or certify E1/binary64 arithmetic.
