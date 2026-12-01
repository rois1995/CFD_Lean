# Independent freeze of indexed periodic scalar MUSCL

The independent reviewer approved MD-MUSCL-X-I/E/S as written in
[PR #117](https://github.com/rois1995/CFD_Lean/pull/117) with no blocking items.

| Pin | Value |
| --- | --- |
| Reviewed revision | `8585f8006b93be9bacb14a7dce0fbd50daf78127` |
| Reviewed base | `4e3ce5f1a21d9fed47c5080c9a54dad609679fb3` |
| Proposal SHA-256 | `d1c27870e91c37cc65ede54767b5236ce0e85fa0b14d49d80ee48f8a416fb53a` |
| Stage oracle SHA-256 | `6a91964a45f77d434d4a81cfb2d8c54764bbbedd79d194f690f3b6c27f79a1b7` |
| MUSCL oracle SHA-256 | `f301e0a83beae6d8f0d2aa02325fe2bfc69581b53312de4c3caa47afc9b3cbc1` |
| LR seam oracle SHA-256 | `afa2a1358aab64597c3878466fd32de5997c185a64f99f73357748f172e8fe28` |
| Periodic mesh oracle SHA-256 | `28029498a27da5ff981157b60a4c9594b4da1aa5189efb1d18e0ec24525ab93f` |
| Fixed-mesh LR oracle SHA-256 | `076065ab7f36b8b6c9bca724bc69d17254f2bfb02da7a757438a4abeec698dce` |

The kernel entry points belong in `CFDLean/Exec/PeriodicMUSCL.lean`
under `CFDLean.Exec.Mesh2D.PeriodicMUSCL`. Its `Mode` has cases
`first`, `musclNone` and `musclBJ`. Bind the refinement theorems
against these operations.

| Claim | Kernel declaration targets |
| --- | --- |
| MD-MUSCL-X-I | `incidences`, `rawGradients` and `factors` |
| MD-MUSCL-X-E | `traces`, `transfers`, `residual` and `forwardEuler` |
| MD-MUSCL-X-S | `ssprk2` and `ssprk3` |

Each forward Euler call reconstructs from its own input. The final SSPRK3
call uses the three-quarter, one-quarter blend specified in the contract.
Reuse the existing scalar arithmetic, periodic geometry and seam data,
upwinding and fixed-mesh scatter. The kernel and rational stage replay
receive an independent review before the separate driver review.

Driver acceptance requires byte-identical existing triangles and patch
routes, the specified periodic options and timestep policy, rejection of
invalid options, nonfinite states or geometry and invalid timesteps, the
closed-form reference means, and the native regression. Record the
resolution study as empirical evidence with no convergence-rate pass
condition. Binary64 accuracy, stability and PDE convergence are outside
the exact-real refinement claims.

[Reviewed proposal](../../specifications/MD-muscl-exec-proposal.md) ·
[Rational stage oracle](../../benchmarks/ReviewCases/md_muscl_exec_oracle.py)
