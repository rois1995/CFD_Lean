# BLK-HO implementation acceptance

The repository owner accepted BLK-HO on 14 December 2026 in the implementation
handoff conversation with the message “Accetto il BLK-HO”. The accepted
implementation is [PR #332](https://github.com/rois1995/CFD_Lean/pull/332), integrated
at commit `4d9c8e472cfaaa26fa49686ea567de78ae7e786f` with tree
`9ee08a0202bbe67b918703f3f30b724bebc1a5e5`. The accepted statements are the
bindings in [the BLK-HO result map](../../specifications/CONTRACTS-BLK-HO-results.json),
under the [independently frozen contract](BLK-HO-Contract-Freeze.md).

The final [Integration run](https://github.com/rois1995/CFD_Lean/actions/runs/49309881592)
checked that tree. The earlier work packages also passed Integration for
[the core contract](https://github.com/rois1995/CFD_Lean/actions/runs/49278487549),
[the reconstruction instances](https://github.com/rois1995/CFD_Lean/actions/runs/49279414627)
and [the Euler paths](https://github.com/rois1995/CFD_Lean/actions/runs/49287751198).
The [native replay](https://github.com/rois1995/CFD_Lean/actions/runs/49285899177)
used the same tree and reported 224 rows across 42 default cases, 2,277
byte-identical output files and passing exact-rational oracle and sensitivity
checks. The implementation review is recorded in the PR handoff.

The Lean claims cover exact-real reconstructed invariant-domain steps and stage
prefixes under their reconstruction, partition, CFL and stage hypotheses.
The native Float runs provide regression and performance evidence. A
backend-specific refinement or error theorem would be needed to transfer the
exact-real guarantee to those runs.
