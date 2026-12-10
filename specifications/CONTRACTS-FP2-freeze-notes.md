# FP2 freeze provenance

In [FP2-LOCAL](CONTRACTS-FP2-proposal.md), the frozen source is the stated
baseline `3340bae0a10b8535b8d996a4b1e5945ea1f94e4f`. The type `σ` is the
private `indexedFirstOrder` body's implicit scalar type parameter, with
`[Scalar σ]`. The public call retains the same eleven arguments at the scope
review revision `7fd8da4072de6d2662acc170595078ade8a45557` and the proposal PR's
original base `c18f1aa8f6b8c1321f49958e3997285b8b671455`. The following command
checks the relevant source files at each revision.

```bash
for rev in 7fd8da4 c18f1aa; do
  git diff --exit-code 3340bae "$rev" -- \
    CFDLean/Exec/E1/SharedInterval.lean CFDLean/Exec/FV/IndexedPeriodicFE.lean \
    CFDLean/Exec/FV/SpatialCompatibility.lean CFDLean/Exec/Kernel.lean
done
```

FP2-TRAJ uses the same finite binary64 width word decoding to `d > 0` as
FP2-LOCAL. Implementation PRs populate the empty declaration bindings.

The [original freeze record](../reviews/CONTRACTS/FP2-Contract-Freeze.md) lists
the proposal and result map digests at `7fd8da4`. The proposal text stays
byte-identical. The post-review result map updates `status` and adds
`scope_status`, `principles`, `freeze_record` and
`reviewed_proposal_revision`. The claim text, declaration lists and baseline
are identical to the reviewed result map. The proposal and freeze record have
separate entries in [the evidence manifest](../evidence/SHA256SUMS).

The targeted packet digest in the historical record identifies the input
reported by that review. The original packet is unavailable in this checkout.
The pinned source and the reviewed proposal and result map can be retrieved
with `git show 7fd8da4:<path>` and checked against the recorded digests.
