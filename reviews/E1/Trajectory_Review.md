# E1T experimental scope freeze and independent review

The independent external reviewer approved E1T-1, E1T-2 and E1T-3 at PR #96 head
`334df7021ac8c10513bb2e05bdcdfd5dc98c37a0`, subject to correcting the revision pin. This record supersedes
the earlier handoff at `8b709e1214b5b464583335e09ca406b3bf280d23`. The owner authorized
freezing the reviewed experimental scope.

Commit `38d0ada` corrected the handoff's candidate pin from `8b709e1` to the exact reviewed head `334df70`.
The restack at `38d0ada` preserved both E1T Lean files, the proposal and the reference byte for byte.
In the result map, only `status`, `review` and `reviewed_revision` changed.

The proposal's pending status line is part of its frozen text. This record and the
`experimental-frozen` result map give the current status. The experimental map is outside
`scripts/verify.py`'s declaration and axiom audit. The evidence checksums pin the proposal
and reference, and CI builds the ReviewCases module and runs the compiled replay.

- [Proposal](../../specifications/E1-trajectory-experiment-proposal.md) at the reviewed revision has SHA-256
  `650a902c2873de50e94e11f68da8780885dee65529a68a24eb16e07c3beacf79`.
- [Proof and replay map](../../references/E1-trajectory-experiment.md) at the reviewed revision has SHA-256
  `ffbf840d84f3685920e2082b6658423e859bafa9f747e313e741770776aafdce`.
- The [result map](../../specifications/E1-trajectory-experiment-results.json) binds
  the three experimental results.

| Result | External review finding |
| --- | --- |
| E1T-1 | Rational iteration casts to the exact-real discrete array trajectory. |
| E1T-2 | Every local E1 comparison starts at the current represented machine state. Every accumulated comparison uses the exact trajectory from the original represented initial state. Acceptance gives finite decoded machine cells and the per-cell accumulated bound at every prefix. |
| E1T-3 | The compiled replay checks all nine output words and rejects each zero-budget control. Its interpretation assumes faithful compiled kernel and checker execution and faithful recovery of the binary64 words. |

The B3 Lipschitz estimate and the fixture calculation `(427/9) * 2^-52` are a
cross-check and motivation for follow-on work. The direct-replay proof obligation
uses the exact rational comparison at every prefix. A general production
propagation theorem needs a separate milestone and a shared-domain retention
condition. The production E1 contract remains one Forward Euler step.
Discretization error is outside both scopes.

Local replay on Linux x86_64 with the pinned Lean v4.36.0 toolchain used
`lake build --wfail ReviewCases.E1.Trajectory e1TrajectoryReplay` and
`.lake/build/bin/e1TrajectoryReplay`. The executable SHA-256 was
`40d746b36f750e6e59b9ecc335516cc28a158134db9abce98c3d3f255907bed6`.
It accepted both supplied `2^-52` budgets, rejected each zero-budget control and matched the nine
expected binary64 words in cell order. Lean reported only `propext`, `Classical.choice` and
`Quot.sound` for both experimental theorem declarations.
