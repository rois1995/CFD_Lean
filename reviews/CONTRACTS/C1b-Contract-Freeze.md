# C1b independent scientific freeze

Claude Opus 5.5 approved the [C1b scientific scope](../../specifications/CONTRACTS-C1b-proposal.md) at `dfb5b956fc7682960c19d150facdf3f4a2109cc8`, based on C1 candidate `4b20f8b311896a75becb7ca8e96fe9d2ce4f1b3e`, on 2026-12-09. The implementer used the owner's `claude-poli` profile at medium effort. The service reported `claude-opus-5-5`.

The initial packet produced no decision. The first substantive review of `2df6a78541b84c51391e4dcaa9365abde423b3e0` returned **CHANGES REQUIRED**. The revision specifies the clipped reconstruction, model, selected Euler domain, graded slope bridge, scope of the C1 refactor and the claim-to-PR mapping. Given the complete bar-state theorem and the separate Euler splitting identity, the reviewer confirmed the generic scalar and Euler sufficient bounds at half-cell width are respectively 1/2 and 1 in the T2 control.

A fresh review at the revised SHA returned **APPROVE**. The reviewer recomputed the rational controls and CFL algebra by hand, traced the supplied guard and array bridges and checked both no-copy freeze criteria. It used the targeted source packet and did not execute Lean or CI. The internal transfer belongs to the proof of the subcell identity. In PR 2 the T2 model must identify the closed interval [0,1] in both its mathematical predicate and its Boolean guard. In PR 3 a more general graded limiter requires a proof that its scaled differences bind to the accepted slope, in addition to the stated slope and mesh bounds.

Implementation and combined acceptance are tracked in the [result map](../../specifications/CONTRACTS-C1b-results.json). The C1 implementation requires its own independent acceptance before a shared three-state algebra refactor.
