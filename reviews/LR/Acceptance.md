# Independent LR acceptance

The independent reviewer accepted LR-K, LR-A, LR-O, LR-R and LR-Z as implemented in
[PR #98](https://github.com/rois1995/CFD_Lean/pull/98), with no blocking items.
[Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/46369947034) and
[Documentation CI](https://github.com/rois1995/CFD_Lean/actions/runs/46369946768) passed on the merged PR head.
Integration CI reproduced the committed evidence.

| Review input | Revision |
|---|---|
| Reviewed implementation | `a93a23191041328ac022076962a70e4930018a6f` |
| Reviewed base | `0751beb5574361a9f602df7f69ddca9bbe88bc92` |
| Frozen contract | `2430f5d99417ce8e378eb152066e210acd067ba3` |

The LR sources and controls match the re-reviewed head
`09be761688e7c28b4774b981cda3b2122c72010b`. The reviewer checked all five claims against the
frozen text, including face-local affine recovery, and inspected the 31 LR theorem entries
in the kernel inventory. Their only axioms are `propext`, `Classical.choice` and `Quot.sound`.

The reviewed [result bindings](../../specifications/MD-linear-reconstruction-results.json) are

- LR-K · `CFDLean.FixedMesh.Reconstruction.gradient_constant`, `CFDLean.FixedMesh.Reconstruction.constant_traces`
- LR-A · `CFDLean.FixedMesh.Reconstruction.gradient_affine`, `CFDLean.FixedMesh.Reconstruction.evaluate_affine`, `CFDLean.FixedMesh.Reconstruction.affine_interiorTrace`, `CFDLean.FixedMesh.Reconstruction.affine_boundaryTrace`, `CFDLean.FixedMesh.Reconstruction.affine_traces`
- LR-O · `CFDLean.FixedMesh.Reconstruction.trace_ownership`, `CFDLean.FixedMesh.Reconstruction.interiorTraces_reverse`
- LR-R · `CFDLean.FixedMesh.Reconstruction.stencil_data_reindex`, `CFDLean.FixedMesh.Reconstruction.determinant_reindex`, `CFDLean.FixedMesh.Reconstruction.validStencil_reindex`, `CFDLean.FixedMesh.Reconstruction.gradient_reindex`, `CFDLean.FixedMesh.Reconstruction.evaluate_reindex`, `CFDLean.FixedMesh.Reconstruction.interiorTraces_reindex`, `CFDLean.FixedMesh.Reconstruction.boundaryTrace_reindex`
- LR-Z · `CFDLean.FixedMesh.Reconstruction.evaluate_zero`, `CFDLean.FixedMesh.Reconstruction.interiorTraces_zero`, `CFDLean.FixedMesh.Reconstruction.boundaryTrace_zero`

Face-local constant corollaries and a library lemma for transporting the recovered gradient
field are optional follow-ups. LR seam amendment 1 has its own freeze checkpoint.
