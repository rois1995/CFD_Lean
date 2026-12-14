# BLK-HLLX implementation acceptance

The repository owner accepted BLK-HLLX on 14 December 2026 in the implementation
handoff conversation with the message “Accetta anche HLLX”. The accepted
implementation consists of the shared HLL kernel and the guarded native drivers
from [PR #327](https://github.com/rois1995/CFD_Lean/pull/327)
and [PR #328](https://github.com/rois1995/CFD_Lean/pull/328). The complete
implementation was integrated at commit `0c47d758fb03d17bb4b779929f1e4900f42d5869`
with tree `eff6c1f28374de998412e6a94a1d6e44d038c3b6`. The accepted statements
are the 20 bindings in [the BLK-HLLX result map](../../specifications/CONTRACTS-BLK-HLLX-results.json),
under the [independently frozen contract](BLK-HLLX-Contract-Freeze.md).

The [kernel Integration run](https://github.com/rois1995/CFD_Lean/actions/runs/49252013207)
and the [driver Integration run](https://github.com/rois1995/CFD_Lean/actions/runs/49263152907)
passed. The [native replay](https://github.com/rois1995/CFD_Lean/actions/runs/49263152932)
used the accepted tree, matched all 39 historical cases byte for byte, and
recorded six convergence measurements across 1D and 2D. Snapshots were
compared at each case's own output cadence. The original 64×64 sheared shock
comparison took 31 minutes and 4 seconds on the CI runner. The replay report
SHA-256 is `49586fdf84626b907e1269ab3cdfd96b12131cb2c022a42813d5d3514e851020`.
The [release comparator run](https://github.com/rois1995/CFD_Lean/actions/runs/49350778394)
accepted all 22 BLK-HLLX comparator targets in all six kernels, including the
two transfer and rate statements included as challenge supplements.

The PR #328 handoff records the Claude Opus 5.5 implementation review, session
`e38bceeb-f0fa-430b-98aa-879b1f567ffb`, with conditional approvals for source,
evidence and merge. The owner supplied the implementation acceptance.

The Lean guarantees apply over the exact
reals under the stated mesh, trace, boundary and stage hypotheses. The native
binary64 runs provide regression and convergence evidence. A backend-specific
refinement or error theorem would be needed to transfer those exact-real
guarantees to the binary64 results.
