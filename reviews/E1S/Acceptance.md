# Independent E1S acceptance

The independent reviewer accepted E1S-1 through E1S-4 as implemented in
[PR #109](https://github.com/rois1995/CFD_Lean/pull/109). The verdict found no
blocking items and authorized merge after recording acceptance and passing CI.

| Review input | Revision |
| --- | --- |
| Reviewed implementation | `2eec6b56b7f67d9508db6efbe1e98996ef93a86d` |
| Reviewed develop base | `c8763d89d3702d020ca7ba95701b70c09088dc32` |
| Frozen proposal and oracle | `712c37dcf9f7299c0417cdd97303fa48121e6d2d` |

| Result | Accepted bindings |
| --- | --- |
| E1S-1 | `CFDLean.Exec.E1.SSPRK3.step_words`, `CFDLean.Exec.E1.SSPRK3.local_bound` |
| E1S-2 | `CFDLean.Burgers.Rusanov.ssprk3Stages_mem_sharedBox`, `CFDLean.Burgers.Rusanov.ssprk3Step_mem_sharedBox`, `CFDLean.Burgers.Rusanov.ssprk3Step_monotoneOn`, `CFDLean.Burgers.Rusanov.ssprk3Step_l1_contraction` |
| E1S-3 | `CFDLean.Exec.E1.SSPRK3.propagation_bound` |
| E1S-4 | `CFDLean.Exec.E1.SSPRK3.checkTrace_sound` |

The reviewer re-derived the five stage contributions, including the separate
coefficient term `A·2^-54`, and checked that the weighted L¹ recurrence applies
to the represented timestep at each prefix. The per-cell corollary is explicit
in `checkTrace_sound` through the accepted E1P lemma `cell_error_le`.
The [result map](../../specifications/E1S-results.json) and [proof map](../../references/E1S.md)
record the accepted checker and its native controls.

E1S made six internal [E1P helpers](../../CFDLean/Exec/E1/Propagation.lean) public for reuse.
Their names are `distance_triangle`, `distance_le_budget`, `decoded_entry`,
`toBits_injective`, `stateOK_sound` and `prefixBounds_get`. Their types are
unchanged, and the accepted E1P bindings are unaffected. The reviewed raw-type
pin, including the eight E1S declarations, is
`5146bd0ffbded6d787a7dbbe11a899658c1f0acabd178e5fef2eedd56e3d071d`.

The acceptance covers arithmetic discrepancy relative to the exact-real,
uniform first-order Burgers SSPRK3 trajectory. The saved trace uses the actual
stages consumed by the solver. Native interpretation assumes faithful execution
of the compiled kernel and checker, faithful binary64 word recovery, and accurate
claimed build provenance. Initialization, timestep selection, driver logic,
diagnostics and discretization error are outside the bound.

The reviewer noted that the box, nonfinite-stage and cell-size fixtures can also
fail their word comparisons. This does not affect the checker soundness result.
The implementation uses a common CLI budget for the five operations and records
the full trace inline. The checker rejects machine stages outside the decoded box,
including a rounded stage that crosses the radius selected from the initial state.

After independent review of [PR #114](https://github.com/rois1995/CFD_Lean/pull/114), E1S-3 also binds the accepted E1P declaration `CFDLean.Exec.E1.cell_error_le` through the catalog's `also_satisfies` field.
