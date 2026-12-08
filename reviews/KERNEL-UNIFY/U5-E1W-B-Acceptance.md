# U5 E1W-B restart checker implementation acceptance

The [independent freeze](https://github.com/rois1995/CFD_Lean/pull/207#issuecomment-7523364979)
approved the [E1W-B pin amendment](../../specifications/KERNEL-UNIFY-U5-E1W-B-pin-amendment.md)
at `1a78f2726ca921ae25b2387381d98396ce88556f`. The
[independent implementation review](https://github.com/rois1995/CFD_Lean/pull/208#issuecomment-7526574489)
approved `acb6fd1c2bd2f4a77bf7d9d44aeca5e4a5244b70` with no blocking items.
[Integration](https://github.com/rois1995/CFD_Lean/actions/runs/48119363133),
[Documentation](https://github.com/rois1995/CFD_Lean/actions/runs/48119362934),
[historical compiled replay](https://github.com/rois1995/CFD_Lean/actions/runs/48119362892)
and the [paired replay](https://github.com/rois1995/CFD_Lean/actions/runs/48119363082)
passed on that head. This change affects no comparator challenge. GitHub merged
[PR #208](https://github.com/rois1995/CFD_Lean/pull/208) into `develop` at
`d137bf1ab1fe639f815131e05879911379a90a22`.

## Amendment acceptance checks

| Check | Evidence at the approved head |
| --- | --- |
| Compiled observations and oracle | The [paired replay](../../evidence/E1/u5-e1w-b-paired-replay.json) matches the accepted short and mixed traces, the native FE and five SSPRK3 stage words, and exact rational local defects and prefix bounds. All 22 ordered rejection controls pass, including the radius-sensitive second FE stage. The rough and over-cap cases reject at prefix 1. |
| Four qualification traces | All 4,000 prefixes match for sine and square, each with FE and SSPRK3 on 64 cells at planning CFL 0.5 and weighted budget `2^-38`. Candidate checker times range from 3.925 to 16.549 s, with every case strictly below 60 s. The same-runner ratios against the pinned shared checker range from 0.996× to 1.014×. |
| Scope, evidence and types | The [ledger](../../specifications/KERNEL-UNIFY-U5-E1W-B-bindings.json) fixes the freeze, source, successor digests and replay. The [result map](../../specifications/KERNEL-UNIFY-U5-E1W-B-results.json) binds the generic radius theorem, the checked prefix guarantee and whole-result equality under KU5-R and KU5-P. All 943 inherited pretty and raw types match, and final CI and independent review passed. |

The [bound paired run](https://github.com/rois1995/CFD_Lean/actions/runs/48106042092)
compiled `dc85cbee48132e20c47cb0554a6d7fcbdd39e4ca` (tree `98d1b683567c23639891fe8a9fe858916d0fa974`)
alongside the original shared checker at
`37934e310edd24b2018511851de501654d5d885b` (tree `7903f17ecef9cb6d29573748acc1c5aedb080e92`). The
report records both executable digests, the pinned toolchain and the runner
image `20261129.15.1`. The downloaded and committed report have SHA-256
`c79255549a470992ba5e7e0cabe1b2326f0aaf9c106cfc189de5a1301b0dc7de`. The native outputs archive has SHA-256
`d3e6db2bd227d952f68b39da9075cdcd555fa65ea33c4a0ee756b7b408594fb1`; GitHub reports SHA-256
`5734ab5fd8983895e7912e565430a7bd7adaa835e382e3bfdad7bbc594a1cfb3`
for the uploaded artifact bundle.

Both current entry points use the same radius operation in the shared scan.
The paired replay also tests the independently rebuilt pinned predecessor.
The E1W-B binding supplies the accepted stage-domain and contraction
witnesses with `B = L = 1`. Its exact rational radius preserves the
dx-weighted L¹ quantity at every accepted prefix.

This review qualifies the generic restart tranche under the
[U5 plan](../../specifications/KERNEL-UNIFY-U5-proposal.md#acceptance-checks).
The shadow tranche and generic interval instance qualification remain
open before U5 acceptance. The reference call-site fence and the separate
[E1E SSPRK3 cost follow-up](U4-Acceptance.md#open-e1e-ssprk3-cost-item) remain
tracked independently.
