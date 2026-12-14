# CONTRACTS finite-volume retirement and composition audit

The inventory starts at the [U4 disposition](../KERNEL-UNIFY/U4-Acceptance.md#ku4-c-disposition) and the
[C3 scope](../../specifications/CONTRACTS-C3-proposal.md#initial-inventory). The active audit baseline is
`9b32816f14b8ed3b628e162d1d52e4207ee8beb2`, tree `7a270c0ee831f2fd1e07bacdf0c0b5a00e4c4b68`.
The [integration build](https://github.com/rois1995/CFD_Lean/actions/runs/49014444416/job/150761128476)
checked this exact tree. It replays the historical cases and checks the named dependency closures and evidence pins.

## Retirement inventory

| Baseline group | Integrated disposition | Archive or live evidence |
| --- | --- | --- |
| `FV1D` array update and transfer | The uniform Burgers and Euler array entries moved to shared stepping. The generic `face`, `firstOrderArray`, `stepArray` and their obsolete comparisons left the active library. Shared model capabilities and state packing still supply the solver. | [Uniform array archive](../../specifications/CONTRACTS-C3-uniform-array-archive-bindings.json), [generic FV1D source, type and executable closure bindings](../../specifications/CONTRACTS-C3-generic-fv1d-archive-bindings.json), [native and historical proofs](../../.github/workflows/c3-fv1d-stage-archive.yml) |
| Periodic 2D steps, transfers, rates and reconstruction | The Burgers and advection drivers use the shared indexed transfers, residual, CFL and tableau. The superseded array implementations, private compatibility adapters and old comparisons left the library. The real face-index reference and shared arithmetic and seam data remain active. | [Stage dispositions](../../specifications/CONTRACTS-C3-periodic-stage-dispositions.json), [residual](C3-Periodic-Residual-Acceptance.md), [rate](C3-Periodic-Rate-Acceptance.md), [reconstruction and transfers](https://github.com/rois1995/CFD_Lean/pull/312), [archive workflow](../../.github/workflows/c3-periodic-stage-archive.yml) |
| `FV2Burgers` binding | The driver binding selects the shared periodic kernel. It remains an active entry point. | [Driver bindings](../../specifications/KERNEL-UNIFY-U2-driver-pin-bindings.json), [native U2 replay and exact refusal](https://github.com/rois1995/CFD_Lean/actions/runs/49014444416/artifacts/16633753779) |
| Indexed 2D Euler transfer | The indexed stage uses the shared oriented model and Rusanov transfer. The signed `Mesh2D.Euler.flux` reference remains for the real and orientation comparisons. Its closure no longer reaches the retired `FV1D.face`. | [Transfer migration](../../specifications/CONTRACTS-C3-indexed-euler-proposal.md), [closure check](../../benchmarks/ReviewCases/C3FVDependencyClosure.lean), [paired native evidence](https://github.com/rois1995/CFD_Lean/actions/runs/49014444425/job/150761128291) |
| Euler interval trajectory | The shared adapter and generic checker retain the accepted soundness and first-rejection statements. The old Euler trajectory checker, array stage and comparison proofs live in the archival checkout. | [Euler stage archive](../../specifications/CONTRACTS-C3-e1-archive-bindings.json), [trajectory, rejection and cost archive](../../specifications/CONTRACTS-C3-E1E-archival-results.json), [replay jobs](../../.github/workflows/certificate-replay.yml) |
| Other E1 and shadow checkers | The shared Burgers bindings retain the real update and native prefix checking. The retired one-step, SSP, dyadic and limiter bodies are covered by exact historical bindings. The active shadow centre and radius calculations remain independent checks under their own scoped contract. | [Burgers checker bindings](../../specifications/CONTRACTS-C3-Burgers-checkers-archive-bindings.json), [E1I-B](../../specifications/CONTRACTS-C3-e1ib-archive-bindings.json), [E1M](../../specifications/CONTRACTS-C3-e1m-archive-bindings.json), [historical Burgers replay](../../.github/workflows/c3-burgers-archive.yml), [shadow contract](../KERNEL-UNIFY/U5-Shadow-Acceptance.md) |
| Arithmetic profiles | The obsolete `fixedEuler2D` and `periodicAdvection2D` tags were removed. The remaining `canonical`, `uniformBurgers`, `gradedBurgersMUSCL` and `fv1d` choices serve the shared kernel and preserve its qualified arithmetic orders. | [Profile disposition](../../specifications/CONTRACTS-C3-obsolete-profile-proposal.md), [shared kernel profile definition](../../CFDLean/Exec/FV/Kernel.lean), [Euler closure bindings](../../specifications/CONTRACTS-C3-euler-profile-closure-bindings.json) |

For names shared by the reconstruction and residual archives, the reconstruction row carries the replacement raw
statement checked in the residual migration. The audit keeps the earlier residual row for the corresponding
earlier contract. The archived stage bindings have no such overlap. The `C3FVDependencyClosure` audit also checks
private names, compiler implementations and simplification dependencies of the selected native and proof roots.

## Qualified development tree and executable closure

The [full integration job](https://github.com/rois1995/CFD_Lean/actions/runs/49025754481/job/150797821948) checked
`0e72aed15663f3a4b610f1ebb31bd58fca9519f7`, tree `a8cdad9ddb6eea518301874d7b458cfa39f9e163`, after activation
of the FP3 selector. Its [compiled evidence](https://github.com/rois1995/CFD_Lean/actions/runs/49025754481/artifacts/16639298443)
records the original native periodic FV1D driver-and-stage closure of 5,841 declarations, the generic periodic FV1D
array and refinement closure of 12,686 declarations, the native multi-block replay and the nine C4 comparisons.
The two shared periodic SSP rows cover different roots. The first checks the two equation refinements, and the second
also includes the advection SSP invariant proof.

The active verifier also runs the [production entry point closure](../../benchmarks/ReviewCases/C3FV1DCertificateClosure.lean).
It starts at the `fv1d` executable's Lean `main`, requires `collectGuarantees`, `collectPrior`, `prepareSSPRK3` and
`issuePreparedSSPRK3` in its closure, and refuses the retired generic FV1D declarations. The
[development build acceptance](FP3-RUN-Acceptance.md) records independent review of the FP3 route actually taken by
`fv1d` and of the exact native replay and package.

## Extension matrix and release evidence

The [composition matrix](../../docs/concepts/composable-guarantees.md#where-each-substitution-is-checked) links
all seven substitutions to their paired controls and exact-real obligations. These modules are imported by
[KernelAudit](../../KernelAudit.lean). The compiled integration verifier also runs the multi-block native replay
through `fv1d` and compares its saved output with the independent rational oracle. The replay covers the two
certified prefixes and the two later-stage CFL refusals. The integration verifier compares the nine C4 Lean
outputs with a separate rational program, including the negative first cell when separate timestep restrictions
hold and the joint restriction fails.

[C4 acceptance](C4-Acceptance.md) records the exact-real scalar periodic FE theorem bindings. The [contributor
guides](../../docs/concepts/composable-guarantees.md#contributor-guides-by-block) identify interfaces and controls
for each block type. For native certificates, the [run evidence guide](../../docs/guides/run-output.md) describes
eligibility and the qualification boundary for a specific executable.
