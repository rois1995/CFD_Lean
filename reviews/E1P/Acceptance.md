# Independent E1P acceptance

The independent reviewer accepted the implementation of E1P-1 through E1P-4 in
[PR #99](https://github.com/rois1995/CFD_Lean/pull/99), conditional on reconciliation with
develop and green CI. Hosted Integration CI and Documentation CI passed on the
reconciled head.

| Review input | Revision |
| --- | --- |
| Reviewed implementation | `8d633f19950a7308c2e45998712153d7e631a03d` |
| Reviewed develop base | `a71fc736d435f422bdd79f582cf7158c02f84781` |
| Frozen contract | `11bffaf02132192c537312845ee18e22a4675c49` |
| Reconciled and verified head | `4fe5fcfbb569fc06323a331156882f467b2759c0` |

The implementation uses finite-box L¹ contraction and the derived CFL `4A·dt ≤ dx` to
propagate the local E1 budgets to all prefixes of a decoded trace. The accepted checker
tests the decoded box and CFL, trace shape, successor bits and one-step E1 budgets.
Its result bounds the arithmetic discrepancy relative to the exact-real discrete trajectory.
Native interpretation assumes faithful compiled kernel and checker execution and faithful
recovery of binary64 words.

The reconciliation preserved the Lean sources, theorem bindings and raw-type pin
`859a4e44daf2353f3f480476381d7bf6f05d3d8063c99558b21336af77f459fe`.
The oracle at the frozen revision `11bffaf` is superseded by the companion word assertion
in `6f33178572a77c01fd24558da961f95b1ed6253f`; its numerical method and earlier checks are unchanged.
The optional generalization of the contraction lemma to cell-dependent endpoints remains outside this acceptance.

The reviewed [result bindings](../../specifications/E1P-results.json) are

- E1P-1 · `CFDLean.Time.l1_contraction`
- E1P-2 · `CFDLean.Burgers.Rusanov.eulerStep_monotoneOn`, `CFDLean.Burgers.Rusanov.eulerStep_l1_contraction`
- E1P-3 · `CFDLean.Exec.E1.propagation_bound`, `CFDLean.Exec.E1.cell_error_le`
- E1P-4 · `CFDLean.Exec.E1.checkPropagation_sound`
