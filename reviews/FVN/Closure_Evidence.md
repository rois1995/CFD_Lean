# FVN implementation closure evidence

This supplement records evidence against the two conditions in the [external source review](Source_Review.md).
The independent reviewer assessed `ad80a2ebd9be12be58d6a6a182a4d19b8a5cf95a`. This handoff checks
the corrected #43 candidate `8eceb6ba55ed14f040ce4254e27ecba4968b7d96` and its FVN sources at merged
develop `a8f77fb30da85a28ec4d7db599d4c5ed04c8f147`. The frozen scope is
`3eb7cae92331f3107caa942aec4b797577e47d67`, covering FVN-U/K/C/A/B/R/M/MB and controls X/BC/E.
[Contract](../../specifications/FV1D-nonuniform.md) · [Result and trusted map](../../specifications/FV1D-nonuniform-results.json) ·
[Proof map](../../references/FV1D-nonuniform.md).

1. **Binding corrected.** `e815760` leaves only `update_weighted_sum` as the FVN-C declaration. The two
   specializations are supporting. The candidate records the regenerated evidence and type pin. The reviewed and
   corrected heads have identical mathematical, trusted challenge and bridge files. The direct FVN files and
   challenge configuration remain byte-identical at the merged baseline.
2. **Candidate machine evidence recovered.** [Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/46031646338)
   and the [sandboxed paranoid comparator](https://github.com/rois1995/CFD_Lean/actions/runs/46031646035) passed on
   the corrected #43 head. The latter checked out the PR merge ref of that head and explicitly ran
   `Challenges/FV1DNonuniform.comparator.json`. Its FVN section lists the nine expected theorem names, reports
   acceptance from the paranoid kernel, lean4lean, nanoda, con-leche, con-ron and the default kernel, and ends
   with “Your solution is okay!”. This is the successful run, distinct from the cancelled check on that PR.

## Technical assessment

- The positive width belongs to the updated cell. The two faces are indexed by the cell and its predecessor, and
  the weighted global balance uses cancellation via the periodic permutation. No mesh ratio is needed for this
  balance or for constant preservation.
- FVN-A rescales centroid differences by the updated cell width and uses half-width offsets at its faces. Affine
  reproduction is local and requires diagonal exactness of the limiter. Equal widths cancel the scaling exactly,
  including for the unlimited reconstruction. FVN-B instead uses piecewise constant traces. Bounds use the sum of
  the adjacent face speeds in the cell condition and TVD uses the two widths about each face.
- FVN-R makes the bound on both reconstructed traces explicit: `θ wL/(wL+wR) ≤ 1` and its right-cell counterpart.
  This is the role of `MeshRatio`; it is a sufficient condition for the certified reconstruction, not a
  necessary criterion for every limiter or mesh. FVN-M uses a monotone Lipschitz flux, both appropriate local
  incremental CFL conditions and the ratio where face bounds are needed. FVN-MB specializes with `KL = KR = 2A`
  and sufficient `8 dt A ≤ w_i` for all cells, with nonnegative time and bounded old data. SSP compositions
  preserve the result stage by stage. The iterated implementation also includes the frozen one-step case.
- FVN-X uses the width-3 cell with neighbors of width 1. At θ = 2 the condition fails since `6 > 4`; the
  scaled differences `(3/2,3/10)` give left state `13/10` for MC vs endpoint `6/5`. FVN-BC fixes the
  individual seam-sensitive Burgers means and their amount `21/5`, and the Euler case pins the three
  width-weighted components `(18,18,17)` and unequal-cell updates. The controls distinguish incorrect width
  or rescaling even when a global sum alone could pass.
- Accepted FVNA uses positive width arrays representing the same mathematical mesh. Its exact-real first-order
  and MUSCL refinement plus transfer specialize FVN; unlimited MUSCL refines the corresponding update without
  receiving a bounded-limiter stability result. The FVNA comparator is separate evidence and does not replace
  the FVN comparator. [FVNA acceptance](../FVNA/Acceptance.md).

**Mandatory requirements from the original review:** the binding correction and candidate verification evidence
are present. **New agent findings:** no mandatory mathematical changes. **Independent external conclusion:** the
recorded verdict was conditional and anticipated acceptance with these two conditions met. Final confirmation
on the corrected head remains pending. No result type, binding, accepted scope or execution code is changed here.
