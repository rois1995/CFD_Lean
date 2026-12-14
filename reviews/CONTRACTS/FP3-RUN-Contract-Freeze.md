# FP3-RUN independent contract and capture freeze

Claude Opus 5.5 at medium effort accepted the statement freeze for candidate
`c85bac24fda2f94543f846af404cbe4edb909320`, tree `5f2da3aeaab03f8ec3cd63f12a7f7a6a8a82c41a`, with scientific proof
revision `4db9bb6f594b1ecadd8029caeb97aa899fb1ecd2`. The review dossier SHA-256 is
`cfedc2311e3404fc321b8127fc3c4bdc98231021b8bfad8bd5f372a8d7e8156d` and the verdict SHA-256 is
`8a694f7a706d6d333cd82b6a1d2f2139605f1d56151bc905a59475b051bb75fe`. This decision covers the [run amendment](../../specifications/CONTRACTS-FP3-run-amendment-proposal.md),
the pure run theorem and the three capture statements. Implementation acceptance and
per-executable native qualification require separate evidence.

The pure tableau equation binds the modeled output. The accepted run uses the decoded
saved words and timesteps. The scoped native assumptions are faithful execution of the
compiled driver, its stateful callback and storage, and the same resolved mesh width
in the solver and the certificate selector. The [capture record](FP3-Run-Capture.md)
identifies those exact sources. Installation requires the reviewed record for the linked executable.

## Reviewed inputs

| Path | SHA-256 |
| --- | --- |
| `specifications/CONTRACTS-FP3-run-amendment-proposal.md` | `0901b0e807f66395525105a7f44eb9382fc89a686215d8bc4ba24fbe663a357c` |
| `reviews/CONTRACTS/FP3-Contract-Freeze.md` | `aa13aa0f9009b96c2a878dab528ae1566919596f4c9273151e078443e5fcdd84` |
| `reviews/CONTRACTS/FP3-Run-Capture.md` | `0013ec77462398f115628a4de4ef3a16830a902decea85f85c8c74d9f3e5150a` |
| `fp/Challenges/FP3Run.lean` | `d27ec60d6fd31605bcaac90a8cff2fd0f6edb03218233c1e0147d237f2d05839` |
| `fp/Challenges/FP3Capture.lean` | `190c7270649468d4a9607e1842766076995925af2e547ad4395069b1e46ecb01` |
| `fp/comparator/FP3-run.json` | `c5b71c0cb87ccaad671ba4f6b596763869a76ec168d315e9c2f14683b25f9fcb` |
| `fp/comparator/FP3-capture.json` | `528c9ee50d6960863cbffeb5192d45e1409d01cf4c755bc1631b0b9568b81ed2` |
| `fp/CFDLeanFP/BurgersFE/SSPRK3Capture.lean` | `033d9997c00b7d63dab1cb8f732fe8fd8b86b1365e91287ea038dd20a5315f22` |
| `CFDLean/Verification/ContractsAPrioriSSPRK3Capture.lean` | `cf951488a54a04403dbd277c90c6a11359e876c7a64e2bd2574424b601fe939e` |
| `benchmarks/ReviewCases/FP2FECallbackType.lean` | `a64911f0414740c7df537cdfce00e61932a0885ef38cd1260c9424cdfffc097e` |

The subsequent prose correction in the run amendment records the integrated driver and
comparator status. The pure observation signature and both comparator configurations stay
at the reviewed scope.
