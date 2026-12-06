# U3 E1 one-step binding implementation acceptance

The [independent freeze](https://github.com/rois1995/CFD_Lean/pull/166#issuecomment-7456928348)
approved the one-step E1 kernel amendment at `5632c7a741158c35ae0a76077b04c14abc26e1ec`.
The [independent implementation review](https://github.com/rois1995/CFD_Lean/pull/167#issuecomment-7457702050)
approved `513ed28f2ce84060637b9442aaaf09534794d141` without blocking items.
Integration, documentation and FP build passed at that head. The accepted sources entered
`develop` at `cdc7a3c7507e715c4a2daac59d6b6850f8c2d6cd`.

## Bound theorem and native evidence

The [U3-E1 result map](../../specifications/KERNEL-UNIFY-U3-E1-results.json) binds
`CFDLean.Exec.E1.real_shared_cell_bound`. The theorem applies the accepted one-step E1
bound to the shared uniform Burgers update through full-array equality. The original
checker, hypotheses, result map and type pins remain in force. The
[active ledger](../../specifications/KERNEL-UNIFY-U3-E1-bindings.json) records the source
revision and dependency digests of the shared replay. The original E1 and experimental
E1T checkpoints retain their own scopes.

The [Integration run](https://github.com/rois1995/CFD_Lean/actions/runs/47649299953) built
`e1NativeReplay` and `e1SharedReplay` on the same runner. The tested merge tree at
`dc856dc22d769444d401c88d3ff6f6bca0fc1283` matches the accepted merge into `develop`.
Both executables produced the independent words `3feaaaaaaaaaaaab`,
`3ff1555555555556`, and `3ff1555555555555`. The shared replay matched the legacy
update on four further inputs and passed eleven rejection controls.
The final run reproduced the [pinned observation](../../evidence/E1/u3-shared-native-replay.json)
with the same executable digests and case outcomes. The legacy executable digest also
matched the historical E1 archive on this runner. The replay compares output words
and records each executable digest, since build provenance can differ across runners.

## Remaining U3 sequence

Follow the [U3 plan](../../specifications/KERNEL-UNIFY-proposal.md#u3-pin-amendments) in this
order, starting with E1P propagation, E1S SSPRK3, E1M limiter, E1I-B and E1I-M interval kernels, E1E Euler,
and E1W-B. Each amendment retains its review gates and existing evidence. The separately
frozen E1T experiment keeps its checkpoint and compiled controls. Rebinding that experiment
would require its own scoped freeze.
