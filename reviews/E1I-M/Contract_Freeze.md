# Independent E1I-M contract freeze

The independent re-review of [PR #136](https://github.com/rois1995/CFD_Lean/pull/136) accepted
E1I-M-1 through E1I-M-4 at `7b178be0a229b460597a247526608ed09c5519dd`. The freeze covers uniform periodic Burgers MUSCL with
the six E0c limiters and FE, SSPRK2 and SSPRK3 through the case-only fv1d interface.
The guarantee concerns arithmetic discrepancy against the exact-real discrete trajectory at
the decoded inputs.

The kernel, interval baseline and oracle dependency pins refer to
`4f45bbad0af866ce6d20ab509aa3ad08188985c8`. The driver pins refer to
`f380a64a615e035c7b071a01c9c461ffe8253057`, which is also the develop base for this freeze.
All 24 source digests match those snapshots and the freeze worktree. The toolchain is Lean v4.36.0.

| Reviewed input | SHA-256 |
| --- | --- |
| `specifications/E1I-M-limiter-proposal.md` | `1b2ccc235fca5898fee55a432f6137bd972d45bf77c942c5396cb3c38993dfe8` |
| `specifications/E1I-M-results.json` before the status change | `8a433151f6231a457091ea3d802a8abf966f18c150e1a4220f515705c3ae5dfe` |
| `benchmarks/ReviewCases/e1im_muscl_oracle.py` | `0ba0d9eab370b6a1bb6608ed3dc26eb5586ccb4d0767500897af155c623cd1ed` |
| `benchmarks/ReviewCases/e1im_case_fixtures.py` | `8156d96900c99e1eb152dc247a510d0aad3924153c9dc94dd9af0ffc60c7617b` |

## Implementation conditions

1. Preserve the existing failure meanings and raw E1I-B theorem types. The sole allowed
   interval baseline edit is appending the exact line `  | undecidedSign` to `Failure` in
   `CFDLean/Exec/E1/DyadicInterval.lean`. The implementation verifier must require that
   removing the line restores the pinned bytes. Add a compiled replay that reaches
   `undefined-division` and distinguishes it from `undecided-sign`. A direct zero-containing
   divisor exercises this failure. At grid spacing q, a positive rounded guard for the van
   Albada slope implies that the product of the minimum operand magnitudes is at least q.
   At least one squared lower endpoint therefore rounds to at least q and their sum excludes zero.
2. Run van Albada SSPRK3 at p = 80 and N·K = 262144. Record the measurement, outcome and
   hosted provenance in the replay output and acceptance record as empirical.
3. Check driver baseline digests against the Git blobs at `driver_revision`. Check kernel,
   interval baseline and oracle dependency digests against the working tree, allowing only
   the constructor append above. Pin the fixture generator digest.

The implementation must run every frozen case with output and both certificate flags and assert
the documented status, reason and prefix. Implementation starts after this freeze merges under
the [standing authorization](../Standing_Authorization.md). An independent implementation
verdict is required separately.
