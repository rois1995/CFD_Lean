# Finite-volume composability contract freeze

Claude Opus 5.5 at medium effort returned **FREEZE** after a fresh read-only
review of the exact proposal, result map, driver and decoder selections,
proof bindings, replay and CI sources. The reviewer used the interactive
`claude-poli` alias and Claude Code 2.1.347. The process exited successfully.
This record freezes the scope. Implementation acceptance is a separate review.

| Binding | Exact value |
| --- | --- |
| [Proposal PR](https://github.com/rois1995/CFD_Lean/pull/344) | #344 |
| Develop base | `b0553dcc230fae0621895813d3927d11ebd17371` |
| Reviewed head | `8e21c8ddaa84852117de995ecc4b5b894ddd0fd9` |
| Reviewed tree | `712963416bb0cde42293df274f3ca540092323dc` |
| [Reviewed proposal](https://github.com/rois1995/CFD_Lean/blob/8e21c8ddaa84852117de995ecc4b5b894ddd0fd9/specifications/CONTRACTS-COMPOSABILITY-proposal.md) SHA-256 | `c569719a0ffd71daab58c952a7d92d77eb5b8484db6d6bbb0e0af63c3d50b7d3` |
| [Reviewed result map](https://github.com/rois1995/CFD_Lean/blob/8e21c8ddaa84852117de995ecc4b5b894ddd0fd9/specifications/CONTRACTS-COMPOSABILITY-results.json) SHA-256 | `9e0c1d7d1766f7ab3f1ef85269feebb72eaf238fe4baceeb064f3f22ed325a3b` |
| Independent session | `176589b9-9e3c-4d42-9694-b2c4cf51c761` |
| Original verdict SHA-256 | `974217332b574e3fffbc99842b3b42eeba256679570c4009937a6e7f3dcb6546` |

The freeze covers COMP-STATE, COMP-MATRIX, COMP-DRIVER and COMP-REPLAY.
The reviewer confirmed the accepted BLK family bindings, the separate
C4 audit and FP3 comparator pins, and the path-specific rejection
outcomes. The reviewer verified that the FP3 adapter can use the original
request bytes and temporary qualification, preserve the original controls
and test the two additional refusals. The old verdicts requested changes
and apply only to their earlier candidate revisions. Hosted replay and
CI remain implementation evidence.

- [x] Principles compliance checked against the exact proposal. The reviewer
  checked the cited principles and sequencing, the reused layers and the
  absence of changes to the common numerical operators.
- [x] The work uses the production model and mesh instances and shares all
  numerical layers. The reviewer approved the single test-harness exception
  for the isolated bubblewrap mounts in the two additional native runs.

The live result map records the freeze, identifies the implementation
checks and pins the completed matrix. The reviewed result-map bytes remain
at the exact proposal revision in the table. The frozen claim identifiers,
hypotheses and scope still govern the implementation.

Proceed under [standing implementation authorization](../Standing_Authorization.md).
