# Independent E1M contract freeze

The independent reviewer approved E1M-1, E1M-2 and E1M-3 as written in
[PR #123](https://github.com/rois1995/CFD_Lean/pull/123). The reviewed head is
`8b5dee59343479c6f548db53d366d210071b3dd3`, based on develop
`b084c8ff62f8dd3085976059a2eab7da1b46f503`.

| Reviewed input | SHA-256 |
| --- | --- |
| [Proposal](../../specifications/E1M-limiter-proposal.md) | `a991cf1979de2402ad84c15c4fa6bfd8dbe32e62d54701477456f17ba935de7c` |
| [Result map](../../specifications/E1M-results.json) before the freeze status update | `5a19d8f8851e995fa3be342cef3ca6ade039e70a52bac5cb94302a7307de394b` |
| [Independent oracle](../../benchmarks/ReviewCases/e1m_limiter_oracle.py) | `a802765874dd4cde36c046b649156bc044fef50dc647d6514fc452aab3c34604` |

## Source pins

The kernel snapshot is `afa398913c04022eb816566533ada8e40fc6c930`. The following files match that
snapshot and the reviewed head. The accepted E1 sources retain their existing verifier pins.

| Source | SHA-256 |
| --- | --- |
| `CFDLean/Exec/Kernel.lean` | `5a01cf45d28ff448ef4a9e823d5c9c6ebb23819ebea49045139b953b90b692ac` |
| `CFDLean/Exec/MusclKernel.lean` | `adf7819d7da436a969a52c76443f61b2661691da03f2d8dd7086f8aa9acac380` |
| `CFDLean/Exec/LimiterKernel.lean` | `ca3223409971be33a593ed31d8e28f64a55e74a083711393ed96db7c9bf32e50` |
| `CFDLean/Exec/LimiterRefinement.lean` | `33570793580a9bc61bd13b992a7d665fc5cefb6aa53fd81d9e02ad2d16910e03` |
| `CFDLean/Exec/RealScalar.lean` | `1ffa874a796385474f160a5508233bf91d48a356d655477beacb78e9ca5ad17c` |
| `CFDLean/Exec/RealScalarSign.lean` | `d0959ddb8e4b4cda2b31b5cc1947ae3bbea5cfb7450ad8f0d12334497d43a6e2` |
| `CFDLean/Exec/E1/Binary64.lean` | `5741ec6216b01a748df80820180e7e2b058bba02666457a0d8dba84f294d5cbf` |
| `CFDLean/Exec/E1/ExactStep.lean` | `6ed302bb09ef4d901bef77466ae82d53c8fd68cb931e4b2cb4a0c1d9ee673567` |
| `CFDLean/Exec/E1/Budget.lean` | `5b42798dca6ff14d3d31b9f9bf7d727825fe116081707c805eb9626063402691` |
| `CFDLean/Exec/E1/Propagation.lean` | `d11d62a92dbff70bce08acaf8c75f686ad73020f6d48b71d303a569228c5c836` |

## Review decision

The one-step obligations and controls are frozen. The E1I propagation options A, B and C
and the recommendation are informative and excluded from this freeze. E1I requires its own
proposal and independent freeze.

Use distinct public names for the E1M pointwise budget comparison and the array comparison,
such as `E1M.withinBudget` and `E1M.compareCells`. Their docstrings identify the private E1
definitions they reproduce. If FV1D-U reroutes the driver before E1M implementation acceptance,
record that the certificate applies only to the pinned E0c step.

Implementation proceeds on a new branch from develop after the freeze merges under the
[standing authorization](../Standing_Authorization.md). Independent implementation acceptance
is a separate decision.
