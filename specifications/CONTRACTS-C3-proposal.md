# CONTRACTS C3 · Retire the shared finite-volume legacy paths

Freeze the retirement inventory and start with the superseded Euler interval checker. The inventory was inspected on `develop` at `34ee30775baa0a41d73f01f24f5ed03010ded06d`. [Result map](CONTRACTS-C3-results.json) · [CONTRACTS legacy criteria](CONTRACTS-proposal.md#6-legacy-retirement-c3)

## Principles compliance

Apply [principle 12](../roadmap/PRINCIPLES.md) to historical references and principles 2, 9, 11, 14 and 18 to shared assembly, proof transport and native evidence. Use the existing kernel, tableau, dyadic adapter and generic checker. The first tranche changes proof dependencies and where historical comparison runs. The production dispatcher already selects the shared Euler checker. It needs no new numerical path.

## Initial inventory

Start with the [U4 disposition](../reviews/KERNEL-UNIFY/U4-Acceptance.md#ku4-c-disposition) and [U5 retained checkers](../reviews/KERNEL-UNIFY/U5-Acceptance.md). Expand each group to declaration-level consumers, exact source pins and replay fixtures before its removal. Source and raw-type pins are migration obligations.

| Group | Active obligations and migration target |
| --- | --- |
| Euler interval trajectory | `FVMain` calls `checkSharedEuler`. Its current soundness proof uses `checkEuler_sound` through full-result equality. E1E results and catalog still name the old checker; the original benchmark, paired replay and U4 cost target still execute it. Migrate the active proof to the shared adapter before archival. |
| Other E1 checkers and Euler array reference | Audit the rational one-step and SSPRK3 certificates still called by `FVMain`, the U5 propagation, limiter and restart migrations, and the `eulerStepArray` dependencies in E1 cast and soundness proofs. Preserve each advertised bound, hypothesis, norm, prefix and rejection contract when rebinding it. |
| 1D legacy array step and transfer | `FV1D.stepArray` and `FV1D.face` anchor 1D refinement and indexed Euler comparisons. Separate these historical definitions from the model operations and state representation still used by the shared path. Move accepted real-step claims to shared-statement equivalents before removal. |
| Periodic 2D reference steps | `PeriodicBurgers`, `PeriodicMUSCL` and their compatibility/refinement modules carry the old FE, supplied-factor and SSP witnesses. Separate still-shared slope or rate primitives from retired whole-step bodies. Preserve the signed Burgers statements and the periodic seam replay. |
| Indexed 2D Euler reference | The independent oriented `Euler2D` flux still depends on `FV1D.face`. Follow the cross-dimension dependency through `Fixed2DCompatibility` and the accepted flux refinements before archiving the old transfer. |
| Arithmetic profiles | Inventory every active and proof-only use of `ArithmeticProfile` in 1D and 2D. Migrate profiles individually. A mathematically equal rearrangement that changes Float words needs an explicit compatibility disposition and fresh native evidence for the changed order. |

## C3-E1E claims and hypotheses

For the uniform first-order Euler FE and SSPRK3 scope already supported by the production checker, derive its existing accepted verdict theorem from the shared adapter and the generic checker soundness. Preserve the word and coefficient binding, CFL and positivity premises, exact discrete reference, norm and covered prefixes. Retain the successful and rejected outputs and performance obligations at the current scope.

## Executable crosswalk and pins

The [production acceptance](../reviews/KERNEL-UNIFY/E1E-Shared-Checker-Acceptance.md) records `checkSharedEuler_eq`, `checkSharedEuler_sound` and the accepted rebind. Use the equality to prove the migration against the exact predecessor before retiring it. Bind the new proof directly to the shared native, interval and real stages. Move old-checker fixtures and comparisons to a clean checkout of the pinned predecessor, with its dependency manifest, artifact provenance and reproduction command.

Inventory the E1E and U3 result maps, source and raw-type pins in the verifier, theorem and guarantee catalogs, and paired certificate workflows. Record the disposition of each existing claim and evidence item in the amendment. Preserve accepted declarations with an equivalent shared statement or a recorded historical binding. Follow existing sign-off requirements wherever a signed statement would change.

## Acceptance checks

1. Show the shared verdict theorem with the existing statement and allowed axioms. Audit its dependency closure for calls to the retired checker and its private numerical path.
2. Run the existing compiled success and ordered rejection controls in the current and pinned historical checkouts. Compare complete results, including the first rejection prefix and serialized evidence, and apply the accepted same-runner performance gate.
3. Prove the historical reference can be reproduced from the pinned checkout. Verify the active library, driver, checker and ordinary build no longer import or call retired code. Check transitive proof and build dependencies as well as direct call sites.
4. Freeze the result map and exact amendment before deletion. Review the migration manifest and both replay paths together on the integrated revision.
