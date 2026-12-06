# U3 E1P propagation binding implementation acceptance

The [independent freeze](https://github.com/rois1995/CFD_Lean/pull/169#issuecomment-7458618835)
approved the propagation amendment at `a11d5be3bd6feb60461e5db32767e99052f42c1e`.
The [independent implementation review](https://github.com/rois1995/CFD_Lean/pull/170#issuecomment-7459558693)
approved `606ea22100ed0438b6f8a54a921e8ec57ee7d17e` unconditionally. Integration,
documentation and FP build passed at that head. The accepted sources entered
`develop` at `3d0252424daa619caa661d53c09a412fa457df94`.

## Bound theorem and native evidence

The [U3-E1P result map](../../specifications/KERNEL-UNIFY-U3-E1P-results.json) binds
`CFDLean.Exec.E1.checkPropagation_shared_sound`. It applies full-array equality to
the accepted checker's successor words and uses the existing real refinement
to relate the shared trace to the original weighted L¹ bound at each prefix.
The original E1P checker, result map and theorem types remain pinned, including
the per-cell declaration used by E1S. The
[active ledger](../../specifications/KERNEL-UNIFY-U3-E1P-bindings.json) fixes the
source revision, 26 dependency digests and replay provenance.

The [Integration run](https://github.com/rois1995/CFD_Lean/actions/runs/47662900248)
on the reviewed head reproduced the [archived observation](../../evidence/E1/u3-shared-propagation-native-replay.json),
including both executable digests. The replay matched 16,396 successor words and
263 exact rational prefix bounds across the three-step, CFL boundary, and
64-cell, 256-step traces. The long-trace bound was `1/1099511627776`.
All nine rejection controls passed, including the non-finite timestep.
The independent Python oracle passed in CI. A separate comparison using its
step function and exact fractions also matched every archived word and budget.

## Remaining U3 sequence

Follow the [U3 plan](../../specifications/KERNEL-UNIFY-proposal.md#u3-pin-amendments) with
E1S SSPRK3, E1M limiter, E1I-B and E1I-M interval kernels, E1E Euler, and E1W-B.
The E1T experiment keeps its separate checkpoint and controls. The U4
implemented-versus-paper record from U0-A1 remains assigned to U4.
