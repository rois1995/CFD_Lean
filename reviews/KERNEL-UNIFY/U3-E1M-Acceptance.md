# U3 E1M limiter binding implementation acceptance

The [independent freeze](https://github.com/rois1995/CFD_Lean/pull/175#issuecomment-7462365297)
approved the limiter amendment at `7ad2a3c2523191872b2e7cecaa66fd13dd1b6db9`.
The [independent implementation review](https://github.com/rois1995/CFD_Lean/pull/176#issuecomment-7463648183)
approved `755bef0d8ae0d2b3539034203672c078192292a6` without blocking items.
Integration, documentation and FP build passed on that head, which entered
`develop` at `3e874cba37a1e7b737fe10cbee14c1feb20b7ae9`.

## Bound theorem and native evidence

The [U3-E1M result map](../../specifications/KERNEL-UNIFY-U3-E1M-results.json) binds
`CFDLean.Exec.E1.E1M.checkSharedLimiterStep_sound`. For all six limiters, the shared
checker binds observed binary64 words to the uniform periodic Forward Euler step
and bounds each cell's arithmetic discrepancy from the exact-real reference.
The supporting declarations `sharedLimiterStep_eq`, `cast_sharedLimiterStep` and
`checkSharedLimiterStep_eq` transport the step, the rational-to-real cast and the
checker decision. The original E1M sources and theorem types stay pinned.

The compiler uses indexed assembly through `@[csimp] sharedLimiterStep_compiled`.
Its Lean equality to the frozen step uses the existing correspondence for
`advanceIndexedProfile` in `CFDLean/Exec/FV/Periodic1D.lean`. The
[active ledger](../../specifications/KERNEL-UNIFY-U3-E1M-bindings.json) fixes the
source revision, 52 dependency digests, replay provenance and the rational sign
instance used by the checker and cast witness.

The [Integration run](https://github.com/rois1995/CFD_Lean/actions/runs/47690460432)
on the approved head reproduced the [archived observation](../../evidence/E1/u3-shared-limiter-native-replay.json),
including both executable digests, all rounded words and rational cells, the two
underflow traces and the checker decisions. The 4,096-cell checker costs are
wall-time observations from the runner. The verifier checks the normalized
observations against the frozen independent oracle.

## Remaining U3 sequence

Follow the [U3 plan](../../specifications/KERNEL-UNIFY-proposal.md#u3-pin-amendments) with
E1I-B, E1I-M, E1E and E1W-B. The E1T experiment keeps its separate checkpoint and controls.
The U0-A1 implemented-versus-paper record remains assigned to U4.
