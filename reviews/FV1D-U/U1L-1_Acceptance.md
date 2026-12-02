# Independent FV1D-U U1L-1 implementation acceptance

The independent reviewer accepted the implementation of U-L1–U-L6 and U-B1–U-B3 in
[PR #120](https://github.com/rois1995/CFD_Lean/pull/120), conditional on green hosted
Integration and Documentation CI on the reviewed head. The reviewer found no blocking items.

> ACCEPT — U1L-1 implementation of U-L1…U-L6 (with amendment 1) and U-B1…U-B3 is accepted at f530dad5, subject
> to green hosted CI on that head.

| Review input | Revision |
| --- | --- |
| Reviewed implementation | `f530dad5b34964e0dc021f8803da2e59490a8d86` |
| Develop baseline | `bd3c7ccb58524cbbfa3c6723d7f598f6a1d8e0c9` |
| Original contract revision | `d7ff84b2575ea8b736b902f651081304f32853ce` |
| U-L3 amendment revision | `1b37aef4f5c910229b61c3df75801369e9686869` |

Hosted Integration CI, Documentation CI and the paranoid comparator passed on the reviewed head.
[Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/46894866063) ·
[Documentation CI](https://github.com/rois1995/CFD_Lean/actions/runs/46894866049) ·
[Paranoid comparator](https://github.com/rois1995/CFD_Lean/actions/runs/46894850337)

The [reviewed bindings](../../specifications/FV1D-unified-results.json) cover the Euler MUSCL
pair and step, aligned minmod compatibility, paired trace admissibility, constant fields,
the three exact weighted totals, and the Burgers graded first-order and WENO SSP guarantees.
The [original freeze](Contract_Freeze.md) and [width-alignment amendment](Amendment-1_Freeze.md)
govern those statements.

The reviewer noted that [EulerReconstructionRefinement.lean](../../CFDLean/Exec/EulerReconstructionRefinement.lean)
adds `eulerFace_real` as a public alias of the private `face_real_euler` lemma. This additive
declaration exposes the existing face equality for U-L2 and preserves all previously accepted
declarations. The four full-step refinements have comparator bridges. The verifier and kernel
inventory cover the remaining U1L-1 bindings. U1L-2 will add comparator entries for U-S1.

FV1D-U remains pending at milestone level, with the result map frozen. U1L-2 covers Euler SSP,
the shared dispatch and the full exact and native replay, with separate independent acceptance.

[U1L-1 proof map](../../references/FV1D-unified.md)
