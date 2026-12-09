# U3 E1S SSPRK3 binding implementation acceptance

The [independent freeze](https://github.com/rois1995/CFD_Lean/pull/172#issuecomment-7460396727)
approved the SSPRK3 amendment at `dc609bdac44b876a71541ba2d8c21e572cefbf1f`.
The [independent implementation review](https://github.com/rois1995/CFD_Lean/pull/173#issuecomment-7461480372)
approved `2e653aa4986c9f2ff858af30cf0c2692845d5319` unconditionally. Integration,
documentation and FP build passed at that head. The accepted sources entered
`develop` at `b22746ec30eab50c489f869322464c503b1a2323`.

## Bound theorem and native evidence

The [U3-E1S result map](../../specifications/KERNEL-UNIFY-U3-E1S-results.json)
binds `CFDLean.Exec.E1.SSPRK3.checkTrace_shared_sound`. The theorem identifies
all five accepted stage observations with the shared SSPRK3 tableau. Each step
uses its recorded timestep throughout its Forward Euler stages. The exact-real
reference retains the original box, weighted L¹ and per-cell bounds at each prefix.
The original checker, coefficient error term, E1S result map and raw types remain
pinned, including the E1P per-cell declaration. The
[active ledger](../../specifications/KERNEL-UNIFY-U3-E1S-bindings.json) fixes the
source revision, 41 dependency digests and replay provenance.

The [Integration run](https://github.com/rois1995/CFD_Lean/actions/runs/47675655039)
on the reviewed head reproduced the [archived observation](../../evidence/E1/u3-shared-ssprk3-native-replay.json),
including all three executable digests and nine rejection outcomes. The accepted
two-timestep case matched the independent oracle's 30 stage words and exact prefix
bounds. The shared replay matched all 40 serialized stage words and every weighted
and per-cell prefix bound in the structured `fv1d` certificate. The verifier
reconstructed its pinned input and trace digests. The driver regression checked
the corresponding solver snapshots.

## Remaining U3 sequence

Follow the [U3 plan](../../specifications/KERNEL-UNIFY-proposal.md#u3-pin-amendments) with
E1M limiter, E1I-B and E1I-M interval kernels, E1E Euler, and E1W-B. The E1T
experiment keeps its separate checkpoint and controls. The U0-A1
implemented-versus-paper record remains assigned to U4, along with consideration
of a common autonomous SSPRK3 tableau abbreviation.
