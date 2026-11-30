# E1T proposal — exact replay for a short Burgers trajectory

Status: proposed experimental scope. Independent review and production freeze are pending.
The [accepted E1 contract](E1-burgers-step-proposal.md) continues to govern each one-step application.

Use the existing periodic first-order Burgers Rusanov–Forward Euler array kernel at fixed represented binary64
width and timestep. The state is nonempty and finite, the width positive and the timestep nonnegative. The
caller supplies a nonnegative rational local budget and a nonnegative rational accumulated budget before replay.

- **Exact-real discrete trajectory.** Start from the exact represented initial state and repeatedly apply the
  exact-real kernel with those same represented parameters. Exact rational iteration computes this reference by
  induction on the E1 rational-to-real correspondence.
- **Per-step machine error.** At each prefix `k < n`, apply E1 to the represented machine state at that prefix.
  This compares the next machine state with one real step from the machine state at prefix `k`.
- **Accumulated arithmetic enclosure.** Compare the decoded machine state independently at every prefix
  `0 ≤ k ≤ n` against the rational iteration from the original initial state. Reject nonfinite words, unequal
  state sizes and any cell outside the accumulated budget. Acceptance gives a per-cell enclosure about the
  corresponding exact-real discrete state. It requires no stability hypothesis because it checks each
  discrepancy directly.
- **Discretization error.** A comparison with the continuous Burgers solution requires a separate spatial and
  temporal error analysis. This experiment bounds only the arithmetic discrepancy on the discrete problem.

The native fixture uses `dx = 3`, `dt = 1`, the represented state `[1, 2, 0]` and three steps with both budgets
`2^-52`. A native interpretation additionally assumes faithful compiled kernel and checker execution and faithful
recovery of binary64 words. Initialization, parameter selection, SSPRK3, other reconstruction, Euler and other
dimensions are outside the experiment.

The experiment replays a small exact reference, whose rational denominators can grow rapidly. For a subsequent
propagation milestone, reuse the [B3 Rusanov flux certificate](../references/Burgers-B3.md#b3-k--lipschitz-certificate)
with constants `2A` in each argument for states in `[-A,A]`. The remaining production work is to bind this estimate
to the exact-real array update and establish or check that both trajectories stay in the shared domain.
That milestone needs a freeze of the domain hypotheses and the propagation claim.
