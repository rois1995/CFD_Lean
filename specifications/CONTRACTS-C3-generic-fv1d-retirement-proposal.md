# CONTRACTS C3 · Retire the generic periodic FV1D array entry points

Approve a scoped C3 migration from the integrated #307 tree
`d339a691d99601ec7dd67b565236a64deefa6f09`
(tree `0c6a60485fb0a3aa9daf7904b443d99e9f159818`). This tranche retires
`CFDLean.Exec.FV1D.face`, `firstOrderArray` and `stepArray` from the active
package after qualifying their consumers on the shared transfer and gather.
Keep the historical programs and signed statements reproducible at their
pinned revisions. The [result map](CONTRACTS-C3-generic-fv1d-retirement-results.json)
records the proposed claims. [CONTRACTS §6](CONTRACTS-proposal.md#6-legacy-retirement-c3)
and the [U4 inventory](KERNEL-UNIFY-U4-proposal.md#cleanup-inventory-at-the-u4-baseline)
govern the archive and qualification.

## Principles compliance

Reuse `FV.rusanov` for transfer, `FV.Periodic1D.advanceArray` for the
ordered periodic gather, and the shared spatial and temporal contracts
for composed updates. Keep the order of the scalar operations, the
empty and singleton behavior, and the accepted arithmetic profiles. In
particular, the `.fv1d` profile scales the sum of the left and right
fluxes by `half`, uses `speed * half` for the dissipative coefficient
and keeps the scaled differences of the canonical periodic update.
Keep exact-real refinement and native observations separate and make the
historical comparisons reproducible. The migration changes the execution
entry points and their proof bindings. It retains the discretization,
accepted hypotheses and operation order.
[Principles](../roadmap/PRINCIPLES.md) · [Sequencing](../roadmap/SEQUENCING.md)

## Claims and hypotheses

| Result | Scope |
| --- | --- |
| C3-FV1D-FACE | Bind each generic Rusanov face consumer to the shared transfer with the same model arithmetic, `half`, states and orientation. Preserve the existing `[Mul α]` interface of the mathematical comparison, including the absence of an extra zero, sign or admissibility premise. |
| C3-FV1D-GATHER | Bind uniform and graded first-order array updates, and generic reconstructed face consumers, to the shared indexed gather. Preserve the periodic stencil, width access, update order and existing `[Mul α]` and `[Div α]` requirements and the graded path's additional `[Zero α]`. Preserve `widthAt` returning zero when its index is outside the supplied width array. An explicit mesh with unmatched sizes keeps that behavior without a new size or positivity check. Exercise empty and singleton arrays, unequal widths and a mismatched width-array size. |
| C3-FV1D-REFINE | Crosswalk the affected exact-real Burgers and Euler FVA/FVNA, WENO and unified dispatch statements under their current premises. Keep the mathematical `CFDLean.FV1D.face` covered by its separate contract. |
| C3-FV1D-ARCHIVE | Preserve byte-for-byte copies of every retired declaration, independent challenge, comparator configuration and raw type at the immutable baseline, including those with a live successor. Record the source hashes at that baseline and retain every archived native replay, including a live rebound case. Audit both the active theorem closure and the ordinary native entry points for the retired implementation. |

This tranche does not change the supported reconstruction or time-scheme
matrix, certificate rejection semantics, arithmetic profiles or accepted
cost limits. Scientific changes would need a separate scoped amendment.

## Executable crosswalk and pins

The baseline Lean inventory records 59 direct consumers and 183 distinct
transitive consumers across 33 modules for the three names combined. Its
two main executable dependency paths are the Euler uniform first-order
branch and the shared reconstructed and graded gather. This inventory
counts proof and definition dependencies together. The paired result map pins
the exact inventory bytes and records the three old names and nine raw-type
consumers. Classify them before
deletion and check ordinary driver imports and compiler paths separately.

Nine catalogued raw types mention one of the retiring definitions.

| Existing bindings | Required witness |
| --- | --- |
| `FV1D.burgers_stepArray_eq_shared`, `FV1D.burgers_stepArray_refines`, `FV1D.euler_refines` | Bind the FVA exact-real endpoints directly to the shared array assembly and preserve the original type in the archive crosswalk. |
| `FV1D.eulerStep_dispatch` | Bind the uniform first-order branch to the shared operator with unchanged remaining selector cases. Check that the Euler interval observation and live dispatcher agree. |
| `burgersWenoStep_refines`, `burgersWenoSsprk2_refines`, `burgersWenoSsprk3_refines` | Match reconstructed face orientation and stage compositions on the graded mesh. Keep the independent reference function `CFDLean.FV1D.face Burgers.physicalFlux Burgers.Rusanov.waveSpeed` in the same `ℝ → ℝ → ℝ` role. Prove its equality to the archived executable face using the archived component formula under the original hypotheses. Preserve the frozen independent WENO challenge and each theorem's own premises, including the SSPRK2 conditions `0 < n` and `0 ≤ dt` and their absence from the SSPRK3 statement. |
| `burgers_nonuniformStepArray_uniform`, `euler_nonuniformStepArray_uniform` | Compare equal-width graded and uniform shared gathers under the current width and size premises. |

Retain the original FV1D unified and nonuniform array challenge sources,
accepted bindings and comparator configurations at the baseline. Use
an active independent comparison of the shared replacements. Check
the exact elaborated types and hypotheses, not just the declaration
names. Inventory the independently checked indexed 2D reference
path as well as native FV1D, dyadic and shadow bindings.

Use the existing model capabilities and transfer. An existing small
model record may still carry input operations while its numerical use
is migrated. Do not copy the retired formula into a second face kernel.
A shared operator receives the corresponding model, transfer and state
data through the established interfaces. Keep the old exact array
equality available in the archive for checking the replacement bridge.
Use the `unitModel` and `advanceGather_eq_profile` bridge with `zero`,
`valid` and `hTrace` only at existing profile sites with `[Scalar α]`,
such as the Euler dispatch. The generic face and first-order proofs
retain only the weaker capabilities stated above.

## Acceptance checks

1. Bind the exact baseline inventory, source and toolchain. Record
   the proof, checker and executable disposition for each affected
   dependency. Qualify the exact old and new declaration crosswalk,
   including the independent statement and comparator boundary.
2. Keep the ordinary driver controls and native binary64 operation
   order, including empty and singleton arrays, equal and unequal
   widths, and scalar Burgers and system Euler where applicable. Compare
   accepted outputs and rejection points with the compiled archive and
   the existing independent references. Keep the existing cost gates.
3. Exercise the affected finite-volume and certificates paths through
   the normal CI, including FVA/FVNA, WENO, unified Euler and Burgers
   selector cases, affected dyadic and shadow controls and the indexed
   2D reference. Confirm the live closure no longer reaches the
   retired definitions or compiler replacements.
4. Regenerate the catalogue, import documentation and audit evidence.
   Record the exact reviewed candidate, then the post-integration batch
   decision on the combined archive and active bindings.
