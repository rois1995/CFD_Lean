# FV1D-U unified numerical options implementation

U1L-1 is implemented and awaiting independent review. It covers the Euler MUSCL
limiter family and the three Burgers SSP compositions. U1L-2 covers Euler SSP,
the shared dispatch and the full exact-real and native replays.

[Contract](../specifications/FV1D-unified-proposal.md) · [Freeze](../reviews/FV1D-U/Contract_Freeze.md) ·
[U-L3 amendment freeze](../reviews/FV1D-U/Amendment-1_Freeze.md) · [Result bindings](../specifications/FV1D-unified-results.json)

| Claim | Binding and proof |
| --- | --- |
| U-L1 | [`eulerMusclCell_refines`](../CFDLean/Exec/UnifiedMUSCLRefinement.lean) aligns periodic owners and neighbors, applies the FVNA-M rescaled differences and E0c slope equivalence, then uses the shared paired selection. |
| U-L2 | [`eulerMusclStep_refines`](../CFDLean/Exec/UnifiedMUSCLRefinement.lean) uses U-L1 at each face endpoint and the E-F real Euler face equality. `Array.ofFn` fixes the length and each state. |
| U-L3 | [`eulerMusclCell_minmod` and `eulerMusclStep_minmod`](../CFDLean/Exec/UnifiedMUSCL.lean) use both freezes. Alignment makes every width access read the stored width. The pair agrees componentwise and then the whole FE array agrees. |
| U-L4 | [`eulerMusclCell_admissible`](../CFDLean/Exec/UnifiedMUSCLRefinement.lean) uses both E-A lemmas for the owner and the paired endpoints. |
| U-L5 | [`eulerMusclCell_constant` and `eulerMusclStep_constant`](../CFDLean/Exec/UnifiedMUSCLRefinement.lean) use zero rescaled slopes and the U-C constant-preserving update. |
| U-L6 | [`eulerMusclStep_weightedTotals`](../CFDLean/Exec/UnifiedMUSCLRefinement.lean) applies U-C conservation to the same face flux in both adjacent updates, for all three real components. |
| U-B1 | [The three SSP refinement theorems](../CFDLean/Exec/UnifiedBurgersRefinement.lean) compose the FVNA-F and B-F Forward Euler correspondences with the accepted array blend over the Shu–Osher forms in `Time.SSP`. |
| U-B2 | [The three weighted-total theorems](../CFDLean/Exec/UnifiedBurgersRefinement.lean) apply FVNA-T or U-C to each Forward Euler stage. The weighted sum is linear and each blend has coefficients summing to one. |
| U-B3 | [The three constant-stage theorems](../CFDLean/Exec/UnifiedBurgersRefinement.lean) use cancellation of identical fluxes, G-P for graded WENO traces, and the same blend coefficient identities. |

The [FVNA proof map](FV1D-nonuniform-array.md) and
[WENO refinement proof map](FV1D-WENO-reconstruction.md) name the accepted dependencies.
U1L-1 follows FVNA's separate comparator-statement pattern for the four new full-step
refinements in U-L2 and U-B1. The [challenge configuration](../Challenges/FV1DUnified.comparator.json)
names the four bridges. The verifier and kernel inventory cover all bound theorems.

| Control | Check |
| --- | --- |
| [Frozen rational oracle](../benchmarks/ReviewCases/fv1d_unified_oracle.py) | Runs unchanged in Integration CI. SHA-256 of stdout is `3df85743c038c58820c2a17943f714b6a0b5677e5b79aa617dd9002996c7104b`. |
| [Independent U-L3 width control](../benchmarks/ReviewCases/FV1DUnifiedAmendment1.lean) | Rebuilds the FVNA-M slope path and checks the short-width mismatch and aligned full-pair equality. |
| [U-L3 production replay](../benchmarks/ReviewCases/FV1DUnifiedMinmod.lean) | Runs the same width controls against `eulerMusclCell .minmod`. |

The smooth sweep and fallback stress use prescribed dissipation speed and are
oracle-only cross-checks. The production Euler MUSCL step uses the physical Euler model.
