# Independent E1M implementation acceptance

The independent reviewer accepted the implementation of E1M-1 through E1M-3 in
[PR #124](https://github.com/rois1995/CFD_Lean/pull/124), conditional on reconciling with
develop, recording acceptance and passing CI. The reconciliation preserves the reviewed
Lean proof and checker modules, the frozen proposal and oracle, and the kernel and E1 source pins.
The replay uses recomputed observations in the NaN-input, zero-width and negative-timestep controls.

| Review input | Revision |
| --- | --- |
| Reviewed implementation | `4729025f7b72f7cfa660e0fa0a8d1d04dd2c73bd` |
| Develop base for reconciliation | `2f991910d7c0e15fa3e144d5437f74acabd00e9e` |
| Post-update implementation head | `7cf1e79c72e1b1dbd3bc43fa83abc7beb160c5eb` |
| Frozen proposal and oracle | `8b5dee59343479c6f548db53d366d210071b3dd3` |
| Kernel snapshot | `afa398913c04022eb816566533ada8e40fc6c930` |

| Result | Accepted bindings |
| --- | --- |
| E1M-1 | `CFDLean.Exec.E1.E1M.cast_isPos`, `CFDLean.Exec.E1.E1M.cast_limiterEulerStepArray` |
| E1M-2 | `CFDLean.Exec.E1.E1M.checkLimiterStep_sound` |
| E1M-3 | Control obligation |

The accepted certificate compares one uniform periodic Burgers Forward Euler step for all six E0c limiters.
The checker binds every observed word to the pinned Float step and proves the real per-cell budget against
the rational reference cast to reals. Float and exact branch outcomes can differ. The exact-real cast and
the existing E0c refinement identify the reference step. Only the pinned E0c step is certified.
Native interpretation assumes faithful compiled kernel and checker execution, agreement of native Float with
Float.Model including word recovery, and faithful build provenance.
[Contract freeze](Contract_Freeze.md) · [Proof map](../../references/E1M.md) ·
[Result map](../../specifications/E1M-results.json)

## Hosted native replay

The compiled `e1LimiterReplay` passed on the reconciled source head. Its checkout was
`3f87f79dfda0fb5649383d8a03970bba05a1ced7` and `uname -sm` reported `Linux x86_64`. The toolchain was
`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`.
The executable SHA-256 was `203fb7ad3f67e5cd43e18bd82312c27e23764cbcc9b2911dc30e68552c288be6`.
Each timing covers one already observed 4,096-cell step, including word binding and exact rational comparison.
[Hosted replay and evidence run](https://github.com/rois1995/CFD_Lean/actions/runs/46902673668)

| Limiter | Checker wall time (ns) |
| --- | ---: |
| none | 63,026,511 |
| minmod | 56,545,213 |
| MC | 75,072,276 |
| superbee | 70,708,073 |
| van Leer | 58,250,739 |
| van Albada | 60,192,456 |

The compiled controls include every limiter, the singleton and coincident-neighbor cases, signed-zero word binding,
the two underflow branch flips, and rejection of an honestly observed nonfinite kernel output.
The reviewed result types are unchanged. The regenerated raw-type pin adds exactly the three E1M declarations to
the develop baseline and preserves the existing types. Its SHA-256 is `3fded214e726e03d8f0ee9227336b573221b90b6199661517fffe6878729c28e`.

E1I remains a separate milestone. The E1M propagation analysis and recommendation are informative.
