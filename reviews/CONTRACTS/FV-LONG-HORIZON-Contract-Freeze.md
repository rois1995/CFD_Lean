# F6 long-horizon proposal freeze

On 15 December 2026 Claude Opus 5.5 at medium effort through
`claude-poli` returned **FREEZE** in a new read-only plan session.
The wrapper returned exit code 0. The verbatim review and checksums
are in the private progress record.

| Binding | Exact revision |
| --- | --- |
| Develop base B | `5bcdcfdd5796062bbc7439851eb4c9972401ee3e` |
| Proposal head H | `13956b21fd2a6da64d12246429ec66595777642c` |
| Proposal tree T | `2646098a35ddf898a41901d0e7feaef160dc0516` |
| Proposal | [Draft PR #375](https://github.com/rois1995/CFD_Lean/pull/375) |

The reviewer cleared the required corrections from the two prior rounds.
The contract binds F6-BASE, F6-B1-CHAIN, F6-E1-CHAIN, F6-RESUME,
F6-STABILITY and F6-CAMPAIGN. The reviewer checked the fixed cases and
dyadic clocks, initial precisions, resource caps, two-sided decisions,
installed controls, proposed proof bindings and calibrated Lean pilots.
The review checked principles 1, 7, 10, 11, 14, 15, 17 and 18.
No shared-kernel exception was requested or approved. Resume must reuse
the existing time loop. The approved scope extends capture, persistence
and checker state. The accepted bindings, build pins, schemes, model and
geometry layers retain their frozen scope.

[Contract](../../specifications/CONTRACTS-FV-LONG-HORIZON-proposal.md) ·
[Result map](../../specifications/CONTRACTS-FV-LONG-HORIZON-results.json) ·
[Acceptance matrix](../../specifications/CONTRACTS-FV-LONG-HORIZON-matrix.json).

This freeze authorizes implementation under the standing authorization.
Production signing and private distribution follow the owner's separate
decision of 15 December 2026. The new milestone still requires component
CI, a cumulative independent implementation review and the isolated
installation checks.
