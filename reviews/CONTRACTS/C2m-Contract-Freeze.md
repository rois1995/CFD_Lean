# C2m independent scientific freeze

Claude Opus 5.5 at medium effort approved the [C2m scope](../../specifications/CONTRACTS-C2m-proposal.md) at `b4171349bfba97562e703685ef70544fb619e197`, relative to `596787c637f365bb1233e57e6b3dcba9e8b4e092`. The two earlier reviews requested changes on `2095861ba604478ad3175a92b6f691b8f586fc89` and `e9e5fca2425069d293d02483d78c2b8bddfaac7b`. The implementer corrected the legacy provenance comparison, driver pin, four adapter bridges, shared reference and norm, selection semantics and coverage of E1 and E1S. The final reviewer returned **APPROVE** for the freeze, both no-copy checks and the bounded driver amendment. The reviewer used the supplied dossier and did not execute Lean or CI.

## Implementation dispositions

- Reuse the qualified checkers, shared numerical operations, fixed-grid producer and registered `fv1d` binary. The Python harness drives that binary directly. The first PR implements typed selection. Proposal approval covers the six promises in the [result map](../../specifications/CONTRACTS-C2m-results.json).
- Preserve the exact historic pins. The implementation review must verify all consumers of the driver, the exact approved edits and their resulting hashes. The implementer confirmed that `driveUnified` is defined in `FVMain.lean`, and that the materialization pin set covers separate 2D files. Place new Lean modules under the existing library.
- Determine configuration eligibility structurally. Explicit widths remain explicit even when all are numerically equal. Keep E1 and E1S as references to their original verdicts. For an adaptive horizon, bound collection per family; an over-capacity trace produces the existing setup-level resource rejection at finish, without certifying a partial trajectory.
- Use the existing array/indexed refinement and sum-of-absolute-differences definitions for the reference and weighted L1 bridges. The exact fourth-prefix error on the proposed fixture is a prediction to check against the compiled run and independent rational evaluation. The scope does not award implementation acceptance or a run certificate.

The full implementation checkpoint is the combined `develop` revision after four PRs. Review the [frozen controls](../../specifications/CONTRACTS-C2m-proposal.md#acceptance-checks), statement and artifact changes and exact replay results at that revision.
