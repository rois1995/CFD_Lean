# E1S first-order Burgers SSPRK3 scope freeze

The independent reviewer accepted the E1S scope as written in
[PR #105](https://github.com/rois1995/CFD_Lean/pull/105) at
`712c37dcf9f7299c0417cdd97303fa48121e6d2d`, based on merged develop
`6d5c5e33c864c6da61fc890992033cddfd919ddc`. The review had no blocking findings.
This decision freezes the following files at the reviewed revision.

| Reviewed file | SHA-256 |
| --- | --- |
| [E1S proposal](../../specifications/E1S-ssprk3-proposal.md) | `39f8da6aa48855e89783d909e16a8a64a617ef790aebff99092d9ec1fc21965c` |
| [Independent two-timestep oracle](../../benchmarks/ReviewCases/e1s_ssprk3_oracle.py) | `876ebcb5e342180ebb34bdd2b9977e31352c2d653d0a12a4943177bd0b750b3b` |

## Module placement

| Obligation | Implementation target |
| --- | --- |
| E1S-1 | Local stage checks in `CFDLean/Exec/E1/SSPRK3Checker.lean` and the local bound in `CFDLean/Exec/E1/SSPRK3.lean`. |
| E1S-2 | Exact SSPRK3 order, retention and contraction in `CFDLean/Schemes/Burgers/RusanovContraction.lean`, using the existing E1P and B-series results. |
| E1S-3 | Variable-timestep prefix theorem and per-cell corollary in `CFDLean/Exec/E1/SSPRK3.lean`. |
| E1S-4 | Trace checker in `CFDLean/Exec/E1/SSPRK3Checker.lean` and soundness in `CFDLean/Exec/E1/SSPRK3.lean`. Native replay belongs in `benchmarks/E1SSPRK3Replay.lean`; driver integration and manifest output belong in `FVMain.lean` and `RunOutput.lean`. |

## Review clarifications

The final two decoded coefficients have total absolute representation error
`abs(fl(1/3) − 1/3) + abs(fl(2/3) − 2/3) = 1/(3·2^54) + 2/(3·2^54) = 2^-54`.
The resulting coefficient contribution to the per-cell budget is exactly
`c = A·2^-54). The two affine rounding budgets compare the observed words with exact
rational sums of products at the represented operands and coefficients.

The inherited decoded CFL is `4A·dt_k ≤ dx` for every step. The ordinary driver keeps
its `0.4` default. The accepting driver control chooses an explicit CFL below `0.25`
and checks the actual represented values, including the box retained by the machine
stages. The experiment compares to the exact-real discrete SSPRK3 trajectory.
Native interpretation assumes faithful compiled kernel and checker execution, faithful
word recovery, and accurate claimed build provenance.

The [result map](../../specifications/E1S-results.json) records the frozen obligations.
The verifier pins the proposal and oracle to the reviewed revision. The hosted controls
run the oracle with its existing E1P Python dependency. The reviewed oracle supplies
fixture evidence pending the theorem proof and compiled controls.

Implementation proceeds under the [standing authorization](../Standing_Authorization.md).
The logical checker and the driver integration can be reviewed as separate changes under
this freeze. Independent implementation acceptance is a separate decision.
