# C1 independent scientific freeze

Claude Opus 5.5 approved the [C1 scientific scope](../../specifications/CONTRACTS-C1-proposal.md) at `ba9f5dc445a0ce22939e76a71995a4e87e0f3b4c`, relative to `286f3097c1577cce970ee0539304297509748bec`, on 2026-12-09. The implementer invoked the owner's `claude-poli` profile at medium effort. The service reported `claude-opus-5-5`.

The first review returned **INSUFFICIENT EVIDENCE** and requested the complete proposal diff, governance and sequencing, existing refinement bridges and concurrent PR scope. A fresh review of the expanded packet at the same commit returned **APPROVE** with no blockers. The reviewer checked the six claims by hand and both no-copy freeze criteria. It relied on the supplied sources and excerpts and did not execute Lean, CI, replays or manifest verification.

The implementation should exhibit both one-sided face identities, select `Real.sqrt` for Euler, and distinguish the area-ignoring legacy Burgers profile from the unit-area canonical model. Positive geometric widths remain necessary for the balance theorem. Exposing a pinned Euler splitting lemma requires the applicable amendment. The frozen Euler bound is the sufficient adjacent-rate condition `dt*(a+b) ≤ 2*dx`. The stagewise Euler claim concerns autonomous real SSPRK2/3.

The [result map](../../specifications/CONTRACTS-C1-results.json) tracks implementation separately. The acceptance decision for the integrated proofs, controls and applicable CI is pending.
