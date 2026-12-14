# CONTRACTS BLK-HLLX independent scientific freeze

Claude Opus 5.5 at medium effort returned **FREEZE** for the exact proposal
revision `97817a4b54ff96b8caf1a681389efa3ffb7cd05c` in [PR 326](https://github.com/rois1995/CFD_Lean/pull/326).
The review session was `8bd217f6-c278-4061-9940-12f612a9ee1d`. The
review used the Git-supplied texts, accepted code excerpts, and independent
exact arithmetic for the example calculations.
[Reviewed proposal](https://github.com/rois1995/CFD_Lean/blob/97817a4b54ff96b8caf1a681389efa3ffb7cd05c/specifications/CONTRACTS-BLK-HLLX-proposal.md) ·
[Reviewed result map](https://github.com/rois1995/CFD_Lean/blob/97817a4b54ff96b8caf1a681389efa3ffb7cd05c/specifications/CONTRACTS-BLK-HLLX-results.json)

- [x] Principles compliance checked against the exact proposal head. The
  reviewer checked the identified generic layers, cited principles,
  sequencing references and dispositions of the design changes.
- [x] Models and meshes enter through the existing capability and mesh
  instances. One polymorphic transfer covers both area projections, the
  checked occurrence-rate reduction is shared, and indexed Burgers uses
  the existing indexed step. The reviewer approved zero cloning exceptions.

The freeze covers the first-order HLL transfer, its real transfer and rate
equalities, the three exact-real mesh paths and the guarded indexed default
Rusanov route. Both new indexed routes use the once-normalized occurrence
rate and unit scheduler scale. The reviewer confirmed the asymmetric and
forced-signal controls and the two-cell normalization control at
`dt = 1/8`. The native convergence measurements and legacy byte comparisons
are acceptance evidence. The case manifest records conditional exact-real
provenance and an unavailable Float certificate for the new routes.
[Milestone workflow](../../CONTRIBUTING.md#milestone-workflow)

The implementation checkpoint is the integrated `develop` revision of
this package with exact bindings, additive raw-type evidence, native control
outputs and green Integration CI. That revision goes to independent
implementation acceptance.
