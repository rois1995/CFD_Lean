# Fully discrete Burgers entropy contract freeze

Claude Opus 5.5 at medium effort returned **FREEZE** for the three claims of
the [C5 contract](../../specifications/CONTRACTS-C5-ENTROPY-proposal.md).
The [standing authorization](../Standing_Authorization.md) applies to the
implementation. The exact candidate and its freeze are recorded here.

| Binding | Revision |
| --- | --- |
| Develop base | `b251de460eeadd2ef8a117d57d071fa8fde43a9d` |
| Reviewed candidate | `0f62a6d73642e61d2a77eb40d7cf29b6c3ae53c2` |
| Reviewed tree | `5e36c6b51717141de5ed3e770f5f994d9ba63b8c` |
| Independent session | `cdf93309-1bd3-4b7f-933e-4aa520e0d15a` |
| Original verdict SHA-256 | `8a2f7797b74ee1739e3c3194f6add56c028b279c3099801ff8d18acf958234be` |
| Proposal | [PR #355](https://github.com/rois1995/CFD_Lean/pull/355) |

The independent reviewer checked the principles and no-copy checklist
against the exact head. No model or mesh is added. No exception was
requested. The scope includes reuse of the scalar B4 balance,
shared periodic profiles, stage transfers, and the shared tableau.
Factoring the transfer access requires equalities for the existing
profiles and conformance to their frozen source pins.

The reviewer confirmed the refusal at negative timestep, the proof
route for the sufficient first-order CFL, the SSP flux weights, the
rational controls and the independent binary64 observation. C5-HO uses
exact ordered-field arithmetic on the covered real and rational
profiles. If the high-order criterion fails and the fallback CFL also
fails, the step reports `first-order-cfl` and retains the high-order
failure reason when available. It reports the actual FE output slot.
The archived reports include the two earlier required revisions. A
separate cumulative ACCEPT is required for implementation.
