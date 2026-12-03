# FV1D-U unified numerical options implementation

[Independent implementation acceptance](../reviews/FV1D-U/Acceptance.md) covers all fourteen claims.
[U1L-1](../reviews/FV1D-U/U1L-1_Acceptance.md) implements Euler MUSCL and Burgers SSP.
U1L-2 implements Euler SSP, shared dispatch, and the exact and native replays.

[Contract](../specifications/FV1D-unified-proposal.md) · [Freeze](../reviews/FV1D-U/Contract_Freeze.md) ·
[U-L3 amendment freeze](../reviews/FV1D-U/Amendment-1_Freeze.md) · [Result bindings](../specifications/FV1D-unified-results.json)

| Claim | Binding and proof |
| --- | --- |
| U-L1 | [`eulerMusclCell_refines`](../CFDLean/Exec/UnifiedMUSCLRefinement.lean) aligns periodic owners and neighbors, applies the FVNA-M rescaled differences and E0c slope equivalence, then uses the shared paired selection. |
| U-L2 | [`eulerMusclStep_refines`](../CFDLean/Exec/UnifiedMUSCLRefinement.lean) uses U-L1 at each face endpoint and the E-F real Euler face equality. `Array.ofFn` fixes the length and each state. |
| U-L3 | [`eulerMusclCell_minmod` and `eulerMusclStep_minmod`](../CFDLean/Exec/UnifiedMUSCL.lean) use both freezes. Alignment makes every width access read the stored width. The pair agrees componentwise and then the whole FE array agrees. |
| U-L4 | [`eulerMusclCell_admissible`](../CFDLean/Exec/UnifiedMUSCLRefinement.lean) uses both E-A lemmas for the owner and the paired endpoints. |
| U-L5 | [`eulerMusclCell_constant` and `eulerMusclStep_constant`](../CFDLean/Exec/UnifiedMUSCLRefinement.lean) use zero rescaled slopes and the U-C `Reconstruction.step_constant` lemma. |
| U-L6 | [`eulerMusclStep_weightedTotals`](../CFDLean/Exec/UnifiedMUSCLRefinement.lean) applies U-C `Reconstruction.step_weighted_sum` to the same face flux in both adjacent updates, for all three real components. |
| U-B1 | [The three SSP refinement theorems](../CFDLean/Exec/UnifiedBurgersRefinement.lean) compose the FVNA-F and B-F Forward Euler correspondences with the accepted array blend over the Shu–Osher forms in `Time.SSP`. |
| U-B2 | [The three weighted-total theorems](../CFDLean/Exec/UnifiedBurgersRefinement.lean) apply FVNA-T or U-C to each Forward Euler stage. The weighted sum is linear and each blend has coefficients summing to one. |
| U-B3 | [The three constant-stage theorems](../CFDLean/Exec/UnifiedBurgersRefinement.lean) use cancellation of identical fluxes, G-P for graded WENO traces, and the same blend coefficient identities. |
| U-S1 | [`eulerSsprk2Step_refines` and `eulerSsprk3Step_refines`](../CFDLean/Exec/FV1DUnifiedSSPRefinement.lean) identify each executable FE route with its finite-indexed exact-real operator. The first-order formula is the FVA-E/FVNA-F oriented update, with replicated widths on a uniform mesh. Accepted minmod and WENO use E-F. Other limiters reuse the equality underlying U-L2. The executable minmod route uses `ε = 0` and the real target uses `ε = 1`. Minmod ignores `ε` definitionally. Componentwise blends then transfer the `Time.SSP` compositions. |
| U-S2 | [The weighted stage theorems](../CFDLean/Exec/FV1DUnifiedSSPRefinement.lean) apply the first-order or reconstructed conservative update at every FE evaluation. Linearity and the Shu–Osher coefficients preserve all three totals at every blend. |
| U-S3 | [The constant stage theorems](../CFDLean/Exec/FV1DUnifiedSSPRefinement.lean) use first-order cancellation, constant MUSCL traces and G-P graded WENO constant traces. Every blend has coefficients summing to one. |
| U-S4 | [The stage trace theorems](../CFDLean/Exec/FV1DUnifiedSSPRefinement.lean) use the paired selection rule behind U-L4 and E-A for the two owners of each face. First order reads the two current means. Each theorem assumes admissibility of the particular FE input it describes. |
| U-I | [`burgersStep_dispatch` and `eulerStep_dispatch`](../CFDLean/Exec/FV1DUnifiedSSP.lean) reduce each combination to the frozen table. Implicit array-width routes replicate the uniform width; explicit routes retain the supplied array. |

The [FVNA proof map](FV1D-nonuniform-array.md) and
[WENO refinement proof map](FV1D-WENO-reconstruction.md) name the accepted dependencies.
The [challenge configuration](../Challenges/FV1DUnified.comparator.json) follows FVNA’s
separate statement and bridge pattern. It covers U-L2, all three U-B1 refinements and both
U-S1 refinements. The verifier and kernel inventory cover every binding.

| Control | Check |
| --- | --- |
| [Frozen rational oracle](../benchmarks/ReviewCases/fv1d_unified_oracle.py) | Runs unchanged in Integration CI. SHA-256 of stdout is `3df85743c038c58820c2a17943f714b6a0b5677e5b79aa617dd9002996c7104b`. |
| [Independent U-L3 width control](../benchmarks/ReviewCases/FV1DUnifiedAmendment1.lean) | Rebuilds the FVNA-M slope path and checks the short-width mismatch and aligned full-pair equality. |
| [U-L3 production replay](../benchmarks/ReviewCases/FV1DUnifiedMinmod.lean) | Runs the same width controls against `eulerMusclCell .minmod`. |
| [Full rational replay](../benchmarks/ReviewCases/FV1DUnified.lean) | Physical contact with first order and every limiter, constant Euler on both meshes, pinned minmod traces, and Burgers stage totals and constants. It also checks representative shared dispatch routes. The exact-square root is local to this control. |
| [Native physical-speed replay](../benchmarks/ReviewCases/FV1DUnifiedPhysical.lean) and [80-digit reference](../benchmarks/ReviewCases/fv1d_unified_physical_reference.py) | Graded Euler van Leer SSPRK3 with nonzero slopes and a nonconstant Euler WENO SSPRK2 field. Compare all 12 components per case with absolute tolerance `2e-13`. The WENO reference uses the frozen oracle’s independent rational moment solver. |

The smooth sweep and fallback stress use prescribed dissipation speed and are
oracle-only cross-checks. The production Euler MUSCL step uses the physical Euler model.


The full rational replay runs under `lake build --wfail ReviewCases`. Run the native
comparison with `python3 benchmarks/ReviewCases/fv1d_unified_physical_reference.py`.
Both run in Integration CI. The binary64 comparisons are empirical checks.
