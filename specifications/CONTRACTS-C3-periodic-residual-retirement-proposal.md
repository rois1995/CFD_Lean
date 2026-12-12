# C3 · Retire the periodic residual entry points

Retire three proof-era executable entry points from the active shared finite-volume library. The baseline is the merged develop revision `1a63cc6bad4003c5041dcc3c31ee0698eaf5b5d9` with tree `ba9e3649ab51a02cbd0a6461659f146e9f4261ac`. See the [result map](CONTRACTS-C3-periodic-residual-retirement-results.json), the [C3 inventory](CONTRACTS-C3-proposal.md#initial-inventory) and the [periodic stage retirement](CONTRACTS-C3-periodic-stage-refinement-proposal.md).

## Principles compliance

Use the existing periodic reconstruction, numerical transfer and ordered scatter layers in the [shared-kernel extension sequence](../roadmap/SEQUENCING.md). Apply principles 1, 2, 7 through 12, 14 and 18 from the [project principles](../roadmap/PRINCIPLES.md). The change removes the periodic wrappers for a zero-boundary scatter and two complete residuals. Use the existing `Mesh2D.scatter` on the same transfer vector with an empty boundary vector. Preserve the order of the fold, the owner and neighbor contributions, and the division and scale order in the existing update. No contributor interface, arithmetic profile, equation, mesh, numerical transfer, limiter or time tableau is added.

## Claims and hypotheses

| Result | Claim and scope |
| --- | --- |
| C3-PER-RESIDUAL-SCATTER | The pinned `PeriodicBurgers.scatterInterior`, `PeriodicBurgers.residual` and `PeriodicMUSCL.residual` each reduce to their corresponding explicit use of `Mesh2D.scatter`. Check the equations with the same arbitrary arithmetic, grid, reconstruction mode and transfer inputs as the archived definitions. |
| C3-PER-RESIDUAL-REFINE | Rebind the active periodic residual and advance proof consumers to that expression. Preserve the existing hypotheses and the independent real references `refResidual` and `refStep`. Keep the mathematical balance, constant-state and explicit-factor results and the accepted arithmetic. |
| C3-PER-RESIDUAL-ARCHIVE | The original types and proofs remain available at the pinned baseline. The active Lean environment, proof closure, public numerical interfaces, driver, native checks and ordinary build must be independent of all three retired names. Preserve the periodic stage replay. |

The factor and gradient assembly, transfer formulas, local CFL rate references and temporal stages retain their own accepted scopes. The independent real references and the current indexed driver remain active and are included in the comparison. This disposal covers only the three residual/scatter entry points and their proof and fixture bindings.

## Executable crosswalk and pins

- Replace `PeriodicBurgers.scatterInterior mesh fs` with `Mesh2D.scatter mesh fs (Vector.ofFn Fin.elim0)`.
- Replace each residual call with the same scatter applied to the surviving model's `transfers` result. The first-order advection branch keeps the existing transfer selection and formula.
- Migrate the named consumers `FV.Periodic2D.advance_eqGeneric`, `advectionAdvance_eqGeneric`, `burgersAdvance_eqGeneric` and `burgersAdvanceWith_eqGeneric`, both `residual_refine` theorems, and `PeriodicBurgers.residualWith_zero`, where they mention one of the removed names. Update the proof bodies of both indexed FE refinements and the existing Indexed2D fixture. The FE refinements retain their published statements.
- Compare the active types against the baseline inventory. Exactly the statements that reference the retired names may replace those references by the shared expression. Bind every changed catalog type explicitly and retain its exact historical counterpart. Check the trusted and any signed Burgers dependencies before such a replacement. Preserve the original source pins by recording a scoped live-to-archive binding for each affected historical source check.

## Acceptance checks

1. At the pinned baseline, check the three generic equations by kernel reduction. Check each catalog statement replacement against the exact archived proposition with the residual expressions unfolded under the original hypotheses.
2. On the candidate, audit the active environment and transitive proof and execution closures for the retired names. Exercise the updated Indexed2D fixture and the unchanged independent real residual and FE references.
3. Rebuild and compare the pinned and current periodic drivers under the same Lean toolchain and arithmetic flags. The existing archived stage replay covers both equations, both periodic geometries, the three reconstructions and the three integrators. Require bitwise agreement on stage inputs, owner and radius, timestep and final outputs. Preserve U2 native cases and later-stage CFL rejection.
4. Record the review of the exact proposal revision and the acceptance decision on the exact tested implementation. Preserve the old source and theorem evidence at a reproducible archive revision.
