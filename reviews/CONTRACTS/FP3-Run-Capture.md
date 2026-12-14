# FP3-RUN capture and native trust boundary

The scientific binding uses the [integrated FP3 proof](https://github.com/rois1995/CFD_Lean/pull/287).
The [run amendment](../../specifications/CONTRACTS-FP3-run-amendment-proposal.md) separates the pure
certificate theorem from the trust in the compiled driver and its IO effects.

## Run data flow

1. In [`runCase`](../../FVMain.lean), `dx := 1 / n.toFloat` is shared through the single resolved `mesh`
   value. The Burgers branch calls `burgersPhysics r mesh n`. The same `mesh`, `r` and `options.integrator`
   form the certificate `Path` passed to `driveUnified`. The FP3 selector accepts the implicit
   `.uniform width` path and consumes precisely that `width`. The manifest `width_word` uses the
   same constructor argument. Explicit widths stay in `.explicit` and are outside FP3.
2. In [`evolveStep`](../../FV1DUnifiedDriver.lean), `prepareSavedStep` returns one dependent record.
   Its equality records the original input, step number and successful `advance`. The driver
   calls `save` with the record and returns that same record when the callback completes.
   `evolveStep_pure_callback` relates its output to the pure tableau. The specialized
   [`burgers_ssprk3_saved_callback`](../../CFDLean/Verification/ContractsAPrioriSSPRK3Capture.lean)
   rewrites to the checker observation for the selected first-order uniform Burgers path.
3. `evolve` supplies the previous emitted step's `output`, `time` and `number` to the next
   iteration. `driveUnified` forwards each successful callback to the same
   [`collectGuarantees`](../../CFDLean/Exec/FV/Contracts/RunManifest.lean) collector.
   For the Burgers branch the component packing is the singleton row `[q]` per cell. The collector
   stores the input, output and timestep from the same saved event and reads them once at finish.
4. Under the manifest's faithful native execution and callback capture assumptions, each row in
   the bounded trace comes from that callback. The proof `capturedSSPRK3Trace` then constructs the
   theorem's pointwise `CapturedSSPRK3` relation. The pure issuer separately rejects bad sizes,
   numbering, word linkage, timestep and prefixes. It checks the observed run without repeating
   a solver step. The accepted bound refers to the decoded discrete schedule.

The pure proofs constrain the callback values and accepted stored trace. The correspondence of the
actual IO loop, mutable collector and compiled arithmetic to those values is a stated native trust
assumption. The replay checks this correspondence for its scoped case and controls, including
changed words, premature refusal, both shadow producers, strict-prefix revalidation and the
four observed blend words. The administrator-installed qualification applies to one exact executable.

The [FP3 capture challenge](../../fp/Challenges/FP3Capture.lean) independently states the generic
pure-output callback equation, the specialization to the uniform Burgers SSPRK3 observation and the
stored-prefix capture relation. The [satellite bridges](../../fp/CFDLeanFP/BurgersFE/SSPRK3Capture.lean)
use the corresponding driver and certification lemmas. The [comparator](../../fp/comparator/FP3-capture.json)
checks those statements without definition holes.

## Tracked source

| Source | SHA-256 |
| --- | --- |
| [`FVMain.lean`](../../FVMain.lean) | `5ebbb90d01631c3c8279d93109754c7c5732af04d88c651ca8303a7a823a4cd7` |
| [`FV1DUnifiedDriver.lean`](../../FV1DUnifiedDriver.lean) | `e1c7b9186dafe88136cbbdae69d81ae08a2821066037ed124c87de6ed3cd1aad` |
| [`RunManifest.lean`](../../CFDLean/Exec/FV/Contracts/RunManifest.lean) | `d875f2cea3c41ec0274694b2b393b41da2c51479bf92c2c22f5a3e06736c1a05` |
| [`ContractsAPrioriSSPRK3Capture.lean`](../../CFDLean/Verification/ContractsAPrioriSSPRK3Capture.lean) | `cf951488a54a04403dbd277c90c6a11359e876c7a64e2bd2574424b601fe939e` |

The original driver patch remains pinned as proposal evidence. The later integrated driver bytes
include the generalized callback proof and the then-current shared FV refinement changes. Applying
the archived patch and comparing the resulting `43eb54e6…` bytes with the tracked `e1c7b918…`
driver shows changes in the Burgers and Euler refinement proofs. `Schedule`, `planRun`,
`prepareSavedStep`, `evolveStep` and `evolve` are unchanged in that diff. The FP3 production
selector changes no bytes in the above four files. The hosted FE callback comparison checks the
current elaborated statement and axioms against the pinned FP2 driver.
