# C4 independent scientific freeze

Claude Opus 5.5 at medium effort approved C4-RESIDUAL, C4-BALANCE and C4-CFL at `33e34748d03254a5790ed7ce16b3eae4a0e5498a`. The [proposal](../../specifications/CONTRACTS-C4-proposal.md) has SHA-256 `e1c1095c61135f12adaa293d3982cd3eb79fb8549ea12c3c882432a3ed1ebd43` and the [result map](../../specifications/CONTRACTS-C4-results.json) at the reviewed revision has SHA-256 `feb39d8e4131b9206b545282bf9aedc7272e1e2f78afb91e5a15e6f261a853ea`. The review dossier has SHA-256 `4db37df0a337ce60ed105ba8e094997b8af76c057f506ff0275624e5cb4bb8b2`.

The reviewer checked the principles and shared-kernel bindings. C4 reuses the periodic mesh and first-order trace, assembles one combined face transfer, supplies the source in the residual function of `fvOperator`, and advances through `advanceFV`. This introduces a diffusive transfer and a source binding. The scope requires no copy of a generic layer and grants no exception.

The implementation review must verify that the transfer and mesh use the same width, that this path uses neither the advection model's standalone flux nor its wave-speed field, and that the rational step casts to the real step at each cell. Check the first-order trace, cell measure and empty exterior tag of the periodic mesh. At zero diffusivity and zero source, compare to the existing advection step. The integrated review covers all three real claims and their controls at the same `develop` revision.

The nine independent fraction fixtures passed locally. This freeze covers the exact-real statements. Machine arithmetic and production driver changes have their own scope and evidence.
