# C3 periodic residual retirement acceptance

[PR #309](https://github.com/rois1995/CFD_Lean/pull/309) merged into
`develop` at `cd54b225c11cd9a422bdb587e847c76f85da99f0`.
The PR head `b53bd9db8880dabb20cd64d64354e29b32545864`, the
tested merge `f17636c2cf03a4cbf2bdf88e3cf82e9cb5d7b27e` and
the actual merge all have tree
`6b3b4c953aaca780d10b25366e7a365688fb097c`. Both merges have
parents `1a63cc6bad4003c5041dcc3c31ee0698eaf5b5d9`
and `b53bd9db8880dabb20cd64d64354e29b32545864`.

The final scoped review by Claude Opus 5.5 at medium effort accepted the
scientific and replay evidence subject to four record-only conditions.
The SHA-256 of the verdict is
`0b863c20cad3f68834e16cc3963232f0939640d476f249ae623e2935df6f2f5b`.
The candidate, base, tested commit and equal trees are recorded above.
The other conditions were verified before the protected merge.

- The root walk rejects an unknown declaration with
  `let some info := env.find? name | throwError "Unknown declaration {name}"`.
  Its roots include `periodicRun` in `FV2Main`. The compiled check
  traversed 15,962 declarations. [Closure check](../../benchmarks/ReviewCases/C3FVDependencyClosure.lean) · [Integration](https://github.com/rois1995/CFD_Lean/actions/runs/48952411660/job/150562513826)
- `git grep -nE 'scatterInterior|PeriodicBurgers\.residual\b|PeriodicMUSCL\.residual\b'`
  on the exact head found matches only in the archive harness, the
  absence checks in the closure harness, the C3 rate-independent
  residual proposal and map, and the historical U2 proposal.
  No active library, driver or workflow uses the removed constants.
- The standalone `native` certificate job skips pull requests.
  The required integration ran the same action and passed. The
  on-demand paranoid job requires a dispatch or label, and the full
  bridge check is a release step. The dedicated archive replay,
  type transport, and applicable integration and FP checks passed.

Lean transported seven source statements with the exact instances
visible in both compiled types. The two Forward Euler types retained
their original raw signatures. The native tests produced 36 identical
periodic stage traces, 19 unchanged U2 runs, and the expected later-stage
CFL rejection. The maximum measured indexed timing ratio was
1.062 against the 1.5 gate. [Archive transports](https://github.com/rois1995/CFD_Lean/actions/runs/48952411679/job/150562513944) · [Periodic replay](https://github.com/rois1995/CFD_Lean/actions/runs/48952411679/job/150562513787) · [Indexed replay](https://github.com/rois1995/CFD_Lean/actions/runs/48952411668/job/150562513428)
