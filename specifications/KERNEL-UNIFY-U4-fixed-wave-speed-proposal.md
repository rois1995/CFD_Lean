# U4 · Share the fixed 2D Euler wave speed

**Decision requested.** Freeze a scoped KU4-C tranche at
`c7fa04eab292d56b57080f9e1761c193a2754c38`. Share the existing oriented
Euler face wave speed between the fixed 2D model adapter and the accepted
flux reference. Record the 1D and indexed 2D audit against the original U4
inventory.
[U4 freeze](KERNEL-UNIFY-U4-proposal.md#cleanup-inventory-at-the-u4-baseline) ·
[Result map](KERNEL-UNIFY-U4-results.json) ·
[Periodic cleanup acceptance](../reviews/KERNEL-UNIFY/U4-Periodic-Cleanup-Acceptance.md)

## Principles compliance

- Provide one physical wave-speed capability for the fixed 2D Euler state
  and oriented area. Preserve area orientation, the supplied `abs`, `sqrt`
  and `max`, and the order of the additions, products and divisions. Keep
  transfer assembly, residual scatter and time evolution in their existing
  layers.
  [Principles §§2, 5 and 17](../roadmap/PRINCIPLES.md#17-new-equation-systems-enter-through-capabilities-not-solver-clones)
- Keep the §12 reference face transfer through `FV1D.face` and the accepted
  refinement statements. Qualify the reused speed with Lean equality and the
  existing independent reference and native byte tests.
  [Principles §§11–12 and 18](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added) ·
  [Sequencing §14](../roadmap/SEQUENCING.md#14-run-provenance-output-and-deterministic-reference-mode)

## Claims and hypotheses

Move the formula already in `Mesh2D.Euler.flux` to
`CFDLean.Exec.Mesh2D.Euler.waveSpeed`. Under the same existing arithmetic
instances `[Add α] [Sub α] [Mul α] [Div α] [OfNat α 1] [OfNat α 2]`, with
no added admissibility premise, its signature is:

```lean
def waveSpeed (γ : α) (abs sqrt : α → α) (max : α → α → α)
    (a : Area α) : State α → State α → α
```

Compute the area length `sqrt (a.1 * a.1 + a.2 * a.2)` once per speed
closure. For each endpoint `u`, form
`abs (normalMomentum u a / u 0) + sqrt (γ * pressure γ u / u 0) * length`.
Apply the supplied `max` to the left endpoint and then the right endpoint
as in the existing definition. Use this same capability in the speed field
of `FV.Fixed2D.eulerModel`. This replaces one duplicate model-specific speed
body. The reference `Mesh2D.Euler.flux` still assembles its numerical
transfer through `FV1D.face`. Production still uses
`Internal.rusanovProfile .fixedEuler2D` with the same component map,
admissibility test, and arithmetic order.

## Executable crosswalk and pins

| Authorized source | Baseline SHA-256 | Allowed change |
| --- | --- | --- |
| [Euler2D.lean](../CFDLean/Exec/Euler2D.lean) | `2048faa799c643a0cc9b0ba2490aeb0a77855df081c433bd3997adba31b59368` | Extract the existing speed expression and call it from the reference transfer. |
| [Fixed2DCompatibility.lean](../CFDLean/Exec/FV/Fixed2DCompatibility.lean) | `9bcad4fa649626453e18bf33738972fc7de6f0d97c6ea5b5802d5634396af5bf` | Delegate the speed field and adjust the local namespace visibility. Preserve `flux_eqGeneric` and `eulerTransfer_eq_legacy`. |
| [Euler2DRefinement.lean](../CFDLean/Exec/Euler2DRefinement.lean) | `80417401a7ec6a3b0452cdc5fc62af0c9536c11831e232f04b7b86f5a9d5abb3` | Expose the factored expression in the existing proof of `flux_refines`, preserving its statement. |

The [U2 driver ledger](KERNEL-UNIFY-U2-driver-pin-bindings.json) continues to
pin `FV2Main.lean` and `FV2Burgers.lean`. The scalar and Euler fixtures still
enter `Fixed2D.firstOrderStep` from the existing indexed driver. The
`flux_eqGeneric` and `eulerTransfer_eq_legacy` bridges remain definitional
comparisons. Leave active U3 sources and the accepted
[raw theorem types](../evidence/raw-types.json) under their existing checks.

## 1D and fixed 2D inventory audit

| Candidate | Dependency and disposition |
| --- | --- |
| `FV1D.stepArray` and `FV1D.face` | Keep as §12 references. The accepted `FV1D.burgers_refines`, `FV1D.euler_refines` and `FV1D.eulerStep_dispatch` at the uniform array boundary, the graded uniform-compatibility results and the fixed Euler flux proof use these definitions. Production 1D routes advance through the shared `periodicPhysics` binding. |
| `FV1D.burgers`, `FV1D.euler`, `pressure` and `triple` | Keep the model capabilities and state packing. The shared Burgers and Euler models already reuse the legacy model's operations directly. The Euler driver's endpoint speed uses those same model operations. The 1D audit found no superseded model-specific body in this file. |
| `Euler2D.flux`, `physical`, `pressure`, `normalMomentum` and `state` | Keep the reference transfer as §12 for `Mesh2D.Euler.flux_refines`, `FV.Fixed2D.flux_eqGeneric` and `eulerTransfer_eq_legacy`. The physical capabilities and state representation are already shared with the indexed driver and model adapter. |
| `FV.Fixed2D.eulerModel.speed` | Remove the separate formula in this tranche and delegate to the speed extracted from `Euler2D.flux`. |
| `FV2Burgers.periodicPhysics` and `burgersPhysics` | Keep the active shared-layer bindings covered by the U2 driver ledger. These bindings have no separate legacy schedule body. |
| E1 `Kernel.lean` | Keep the independent `eulerStepArray` and legacy schedule reference. The U3 E1 ledger pins the file and accepted statements include `E1.cast_step` and `E1.checkStep_sound`. The shared evaluator depends on the scalar operations and coefficients defined there. |
| Periodic spatial and rate references and `PeriodicMUSCL` schedules | Keep under the §12 disposition recorded in the [periodic cleanup acceptance](../reviews/KERNEL-UNIFY/U4-Periodic-Cleanup-Acceptance.md). |

Two periodic schedule bodies have already been removed. This tranche proposes
one additional removal. The retained legacy operations above have no
additional pending pin amendments in this tranche.

## Acceptance checks

1. Freeze with independent review and required CI on the exact proposal head.
   For implementation, audit the three source diffs and confirm that the
   reference and shared transfer still reduce to the same arithmetic in
   `flux_eqGeneric` and `eulerTransfer_eq_legacy`. Preserve the exact-real
   statement of `Mesh2D.Euler.flux_refines` and all accepted raw types.
2. Run the existing [indexed fixture controls](../benchmarks/FV2DIndexedCaseReplay.lean)
   and the frozen [U2 native replay](../scripts/replay_u2_native.py) with
   the same baseline, toolchain and runner. Check both Euler and both scalar
   fixtures, the other U2 cases and the CFL-stop partial output. Keep the
   U1 native byte regression and Integration and Documentation checks.
3. Record the removal, source and binary identities and native reports.
   Obtain independent implementation acceptance on the exact candidate
   head. The E1E timings have their own acceptance check in U4.
