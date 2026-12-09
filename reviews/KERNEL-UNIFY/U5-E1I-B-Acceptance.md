# U5 E1I-B direct interval implementation acceptance

The [independent freeze](https://github.com/rois1995/CFD_Lean/pull/201#issuecomment-7508734113)
approved the [E1I-B pin amendment](../../specifications/KERNEL-UNIFY-U5-E1I-B-pin-amendment.md)
at `1165e6d43d752cc36d51fca7ad9887e939c31863`. The
[independent implementation review](https://github.com/rois1995/CFD_Lean/pull/202#issuecomment-7510991492)
approved `a0baee3334d069a0676c1afc16d628f03ccd6565` with no blocking items.
[Integration CI](https://github.com/rois1995/CFD_Lean/actions/runs/48015931584),
Documentation CI and the FP build passed on that exact head. GitHub merged
[PR #202](https://github.com/rois1995/CFD_Lean/pull/202) into `develop` at
`b87c2375fefca81a0b20673ad9ecf3923482eed2`.

## Amendment acceptance checks

| Check | Evidence at the approved head |
| --- | --- |
| Compiled FE and SSPRK3 controls against U4 and the rational oracle | The [paired replay](../../evidence/E1/u5-e1i-b-paired-replay.json) matches native words, both interval endpoints, per-cell and weighted L¹ bounds, and ordered summaries for all five short prefixes. It covers near-sonic inputs, two plateau cases, signed zero, width growth and all 13 ordered rejections with their failing prefixes. The absorbing-error, zero-boundary division/max/absolute-value and late-stage SSPRK3 failure controls pass. |
| Same-runner costs | The twelve Forward Euler and SSPRK3 cost traces at 64, 512 and 4,096 cells, precisions 64 and 80, and the accepted step counts have identical numerical observations. The observed U5-to-U4 checker time ratios range from 1.016× to 1.045×. |
| Revision, fixture, runner and theorem pins | The [ledger](../../specifications/KERNEL-UNIFY-U5-E1I-B-bindings.json) fixes the frozen scope, source revision, dependencies and replay digest. The replay records the source tree, toolchain, fixture and five executable digests, and Linux x86_64 runner image `20261129.15.1`. The [result map](../../specifications/KERNEL-UNIFY-U5-E1I-B-results.json) binds 21 checked declarations under KU5-A, KU5-L, KU5-D and KU5-P for this tranche. All 913 inherited pretty and raw types match, and final CI and independent review passed. |

The [bound source run](https://github.com/rois1995/CFD_Lean/actions/runs/48006834430)
compiled `ed96255894602c0c72257fec0160b02dc8da7834` (tree
`f0e96ebe3a678bb0dad3fcb8bb1ed72e55748f26`) alongside the original U4 checker at the pinned base
`8cdd8872dacdf6855c38f09c754e989a4fb19f54`. The paired replay and its
upload passed. The verifier steps subsequently failed on that source-only
commit, before the ledger and catalog were present. The downloaded replay
JSON and the committed replay have SHA-256
`c301a34f5ef72fd47124d585774463218f6d55aaf69006f6bedea76bde352244`.
GitHub reports SHA-256
`eb40a8a099871e7282d0600c57f9b6ac132bb6521cf0b709b186dbe36a6b5fa9`
for the uploaded artifact archive.

The U3 entry points delegate to the U5 checker. Whole-result equality to
the legacy checker preserves success values and first rejections.
`directBurgersAdapter_sound` uses the instantiated lift, transfer, uniform
scalar advance and tableau laws. The periodic route gathers face values.
`scatterSlots_related`, `volume_related` and `advanceFE_related` are checked
generic laws whose instance coverage remains open. `advanceUniformScalar_related`
is specific to the accepted uniform Burgers arithmetic profile.

## Remaining U5 work

The [U5 plan](../../specifications/KERNEL-UNIFY-U5-proposal.md#accepted-checker-migration-inventory)
continues with scoped E1I-M and E1W-B amendments, then the restart and
shadow tranches. The next build registration or workflow edit needs a
successor rule that preserves the E1I-B pins. The review also carries
forward the preamble check for `SharedInterval.lean` and the call-site
fence for retained reference bodies. The
[E1E SSPRK3 cost follow-up](U4-Acceptance.md#open-e1e-ssprk3-cost-item)
remains a separate item.
