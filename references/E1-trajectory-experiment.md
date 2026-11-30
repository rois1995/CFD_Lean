# E1T experimental proof and replay map

The [proposal](../specifications/E1-trajectory-experiment-proposal.md) and
[draft result map](../specifications/E1-trajectory-experiment-results.json) define a short,
fixed-step experiment. The declarations live in the
[opt-in review module](../benchmarks/ReviewCases/E1/Trajectory.lean).

- `cast_run` lifts the accepted E1 rational-to-real correspondence through iteration.
- `checkTrajectory_sound` gives a local E1 acceptance at every step and a separate
  arithmetic enclosure against the exact-real discrete trajectory at every prefix.
  Finiteness and a cell's accumulated bound come from decoding its machine output and
  comparing it with the exact rational iterate.
- The [native control](../benchmarks/E1TrajectoryReplay.lean) checks all three output
  arrays against independently evaluated words and exercises rejection with zero local or
  zero accumulated budget.

```sh
lake build --wfail ReviewCases.E1.Trajectory e1TrajectoryReplay
sha256sum .lake/build/bin/e1TrajectoryReplay
.lake/build/bin/e1TrajectoryReplay
```

The replay assumes faithful compiled kernel and checker execution and faithful recovery of binary64 words.
For the fixed three-cell case, a separate operations-by-order binary64 replay and
exact rational evaluation give the following maximum cell discrepancies.

| Step | Local machine error | Accumulated arithmetic error |
| --- | --- | --- |
| 1 | `1/6755399441055744` | `1/6755399441055744` |
| 2 | `2001599834386887/40564819207303340847894502572032` | `5/81064793292668928` |
| 3 | `74059193872314823/973555660975280180349468061728768` | `1/10133099161583616` |

Each error is at most `2^-52`. This bound concerns the exact-real discrete array trajectory from
the represented input values. The experiment does not change the production
[E1 result map](../specifications/E1-results.json) or provide a discretization error estimate.

## Stability estimate for the fixture and follow-on contract

The existing [Rusanov flux bounds](../CFDLean/Schemes/Burgers/RusanovMuscl.lean) give a change of
at most `4 A e` per face when two states differ by at most `e` in each cell and both stay in
`[-A,A]`. There are two faces per update. The triangle inequality gives an exact step change
of at most `(1 + 8 A dt/dx) e`. Adding the accepted local E1 budget yields the recurrence
`e[k+1] = (1 + 8 A dt/dx) e[k] + b[k]`, starting at zero for identical represented initial data.

For this fixture, the replayed exact and decoded machine states lie in `[-2,2]`. Substituting
`A = 2`, `dx = 3`, `dt = 1` and `b[k] = 2^-52` gives the independent three-step upper
bound `(427/9) * 2^-52`. The checked exact-replay enclosure above is tighter for these data.
A separate propagation milestone should formalize the array estimate and either prove domain
retention or check the shared domain at each step. An exact-state CFL bound alone does not
establish domain retention for the machine state.
