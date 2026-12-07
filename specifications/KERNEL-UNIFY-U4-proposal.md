# KERNEL-UNIFY U4 · Compatibility cleanup and model extension

**Decision requested.** Freeze U4 on the post-U3 baseline
`bcc9b0e21dfe36c8fd20846b94bfecede32711b1`. Consolidate repeated helpers,
document the implemented extension points and qualify changes against the
accepted drivers and certificates. Deliver contributor documentation,
helper and compatibility changes, and cost measurements in reviewable PRs.
[Architecture and stages](KERNEL-UNIFY-proposal.md#stages-and-acceptance-gates) ·
[Result map](KERNEL-UNIFY-U4-results.json)

The eight U3 bindings are accepted for E1, E1P, E1S, E1M, E1I-B, E1I-M,
E1E and E1W-B. E1T remains an experiment with its own frozen checkpoint
and controls. A shared-kernel rebinding of E1T requires its own freeze.
The generic interval and shadow certificate engine and the E1W-E certificate
remain U5 work under their own scoped proposals.
[U3 amendment inventory](KERNEL-UNIFY-proposal.md#u3-pin-amendments) ·
[E1T checkpoint](../reviews/KERNEL-UNIFY/U3-E1-Acceptance.md) ·
[U5 scope](KERNEL-UNIFY-proposal.md#u5-generic-certificate-engine)

## Principles compliance

- Preserve exact-real and arithmetic-polymorphic signatures, accepted result
  types, floating operation order, directed area and incidence order, and
  rejection and observer order. Use the existing tableau and indexed periodic
  FE refinement for the shared helper proofs.
  [Principles §§1–2 and 11](../roadmap/PRINCIPLES.md#1-the-trusted-object-is-the-formal-statement-and-checked-proof) ·
  [Sequencing §13](../roadmap/SEQUENCING.md#13-e1--machine-arithmetic)
- Document the model, mesh, component, reconstruction, flux and time interfaces
  actually exercised by U1/U2. Require model extensions to supply capabilities.
  Generalize a missing capability with equality witnesses for existing
  instances before adding a new instance. Preserve the canonical profile
  decision for new instances.
  [Principles §§3–7 and 16–18](../roadmap/PRINCIPLES.md#17-new-equation-systems-enter-through-capabilities-not-solver-clones) ·
  [Sequencing §§4–5](../roadmap/SEQUENCING.md#4-general-fixed-control-volume-geometry)
- Maintain the legacy reference entry points needed by the exact replay and
  proof pins. Measure cost on paired runner inputs and keep timing observations
  separate from checked numerical outcomes.
  [Principles §§12 and 14](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added) ·
  [Sequencing §14](../roadmap/SEQUENCING.md#14-run-provenance-output-and-deterministic-reference-mode)

## U0-A1 implemented and paper-only levels

This table is the forward U0-A1 inventory at the U4 proposal base. An
implemented entry names an exercised path and its domain. The paper column
names the architecture exercises and interfaces awaiting implementation.

| Level | Implemented and exercised | Paper checks and later extensions |
| --- | --- | --- |
| 1 · Mesh and topology | Runtime `FV.Mesh` with periodic 1D widths, Cartesian and sheared periodic 2D views, and indexed triangles and patches. | Unstructured SU2 reader, general physical marker validation and tetrahedral 3D meshes. |
| 2 · Discrete space and field | `FV.Space`, `cellSpace`, indexed cell and incidence views for finite-volume means. Median-dual state and volumes exist in accepted M1–M5, with a separate binding. | DG cell polynomials, continuous P1 nodal field layout, constrained DoFs and conforming refinement layouts. |
| 3 · Physical capabilities | `FV.Model`, scalar and conserved component maps, Euler admissibility and model speed. Periodic 1D advection, Burgers and Euler. Periodic 2D scalar advection and Burgers. Fixed 2D scalar upwind and Euler Rusanov fixtures. | General viscous/source capabilities and new multidimensional Euler routes under their own contracts. |
| 4 · Semi-discrete operator | Ordered FV transfer, signed residual and volume mass action through `FV.SemiDiscrete`, with periodic exact-real refinement and fixed indexed amount balance. M1–M5 already provides the median-dual assembly. | DG p = 0 correspondence and continuous P1 FEM weak residual and non-diagonal mass solve. |
| 5 · Shared components | First order, periodic 1D MUSCL and WENO, periodic 2D scalar gradient and limited reconstruction, oriented Rusanov/upwind transfer, indexed stage-local component lift. | DG/FEM quadrature and shared higher-order PDE and geometry operators beyond the exercised FV domains. |
| 6 · Boundary conditions | Periodic neighbors and fixed indexed externally supplied face states. | SU2 marker-to-condition mapping, physical inflow/outflow and a general boundary-stencil qualification. |
| 7 · Time and solvers | Explicit FE, SSPRK2 and SSPRK3 through `FV.runTableau`; legacy driver observer and failure-order comparisons. | Implicit methods, pseudo-time and steady solvers, and adaptive mesh changes between steps. |
| 8 · Execution and provenance | Scalar-polymorphic operations, serial indexed paths, case-only `fv1d` and both `fv2d` routes with archived native cases and byte comparisons. | Parallel partitioning and reduction refinements, plus execution for new methods and dimensions. |
| 9 · Certificates | Accepted E1 families with separate exact-real refinement, interval, restart and word-binding checks. U3 connects the eight accepted families to shared numerical operations. | U5 generic interval and shadow engine, and separate E1T and E1W-E decisions at their stated scopes. |
| 10 · Adaptation | Fixed mesh and space throughout each explicit schedule. | Periodic 2D h-refinement, subface incidences, conservative parent-to-child transfer and later adaptive reconstruction. |

[U0 level definitions and paper checks](KERNEL-UNIFY-proposal.md#library-architecture-and-paper-checks) ·
[SU2 boundary paper check](KERNEL-UNIFY-U2-proposal.md#fifth-u0-paper-check--su2-mesh-with-physical-boundary-conditions) ·
[U1 driver record](../reviews/KERNEL-UNIFY/U1-driver-implementation.md) ·
[U2 acceptance](../reviews/KERNEL-UNIFY/U2-Acceptance.md)

## Claims and hypotheses

| ID | Required U4 result |
| --- | --- |
| KU4-D | Publish the level inventory and contributor instructions. Add the dimension rule to Principles §17, the model and dimension extension rule to `AGENTS.md`, the first 3D milestone condition to Sequencing §4, and actual extension paths to `ARCHITECTURE.md` and `docs/CONCEPTS.md`. The first 3D kernel PR must use the shared layers and carry advection, Burgers and Euler as instances from that PR. |
| KU4-T | Share the pure autonomous SSPRK3 slot readout. Prove that the five observations are the two initial FE results, the first blend, the third FE result and the final blend in their current order. Reuse the current effectful interpreter and its equality for the audited paths. |
| KU4-I | Share the indexed periodic FE compilation bridge and expose the rational specialization of `eulerStepArray_eqGeneric` under the accepted `ratScalar` instance. Retain every arithmetic profile, state shape and incidence assumption. Keep the existing compiler substitutions and public declarations supported by exact equality. |
| KU4-C | Produce an evidence-based removal and retention list, confirm every accepted type and dependency pin, replay old and candidate routes, and isolate the E1E cost difference with paired measurements. |

U4 qualifies cleanup in the implemented U1–U3 domains. New arithmetic
profiles, mesh readers, PDE models, fluxes, reconstruction schemes,
certificates and scientific bounds require their own scope. The E1E cost
investigation uses benchmark instrumentation around the accepted code paths.
Any subsequent production dispatch or numerical optimization requires its
own evidence and, where a pin changes, the scoped pin amendment.

## Executable crosswalk and pins

- The model entry points are `CFDLean.Exec.FV.Instances.Advection`,
  `Instances.Burgers` and `Instances.Euler`. Mesh adapters live in
  `Periodic1D`, the periodic 2D compatibility layer and `Indexed2D`.
  Document `FV.Model`, `Components`, the scalar reconstruction and
  state lift, oriented transfer, ordered residual and `runTableau`.
  Explain the earlier periodic 2D advection coupling of flux and
  reconstruction and the repeated Burgers transfer and update wiring.
- The pure SSPRK3 helper reads the existing `FV.runTableau.evaluate` slots
  once and exposes the five ordered outputs. Its first consumers are
  `SSPRK3.observeShared` and `Restart.sharedNativeStages`. The audited
  Euler and MUSCL paths use `FV.ssprk3Tableau_autonomousM` and retain their
  callback order and short-circuit behavior. Record a separate witness
  for every producer that changes.
- Factor the common array readout and equality proof around
  `FV.Internal.advanceIndexedProfile` and
  `FV.Periodic1D.advanceIndexedProfile_get`. Preserve the arithmetic
  parameters and existing `@[csimp]` surfaces in `SharedLimiter`,
  `SharedInterval` and `EulerInterval`. Keep the rational equality an
  exact specialization of the accepted generic theorem. Start with
  additive helpers to give the migrations a stable proof target.
- For each cleanup candidate, inventory imports, native call sites, bridges,
  raw public types, verifier checks, earlier ledgers and replay references
  at the exact base. Record the dependencies that still use it and the
  equality and replay required for any removal. Keep historical artifacts
  and compatibility names used by accepted statements. Apply the established
  scoped pin-amendment workflow before changing protected source or dispatch.
  Check the overlapping U3 ledgers together at every migrated head.

## Acceptance checks

1. Review the ten-level inventory and verify the extension instructions
   against the actual U1/U2 code and accepted driver routes. Record how the
   3D contributor gate would apply to the first 3D kernel proposal.
2. Check the Lean helper equalities and proof inventory, including old and
   candidate FE/SSPRK3 stages, all five slot observations, exact rational
   compatibility and affected empty and singleton cases. Keep accepted
   declarations, theorem types, axiom policies and original validation order.
3. Build the baseline and candidate with the same pinned toolchain and runner.
   Compare the affected U1 and U2 native cases and preserved user-visible
   output bytes, including CFL stop and partial output. Replay each affected
   E1 family with its accepted positive and negative controls and compare
   its certificate words, bounds and first failure. Preserve E1W-B's
   original 1,000-step qualification and 60-second checker gate.
4. Measure all six E1E qualification rows and carry the four paired E1W-B
   timings as the Burgers reference. On representative E1E FE and SSPRK3
   inputs, time the legacy and shared numerical schedules in plain Float and
   time the matching `Eval 80` stage work with the accepted audit. Measure
   the complete interval checker separately. Use the same decoded inputs,
   stage order, runner, toolchain and warm-up policy for each relevant pair.
   Check Float words and `Eval` summaries separately. Record per-stage or
   per-check timings and repeat measurements to evaluate whether storage,
   component/transfer evaluation, audit, or the tableau accounts for the cost.
   Use shared ≤ 1.2× legacy on every E1E row as the target for clearing the
   cost follow-up. If a row exceeds the target, keep the measured item open.
   [E1E baseline and open cost item](../reviews/KERNEL-UNIFY/U3-E1E-Acceptance.md) ·
   [E1W-B reference timings](../reviews/KERNEL-UNIFY/U3-E1W-B-Acceptance.md)
5. Record the exact audited source revisions, executable digests, fixture
   identity, runner context and check results. Require green Integration and
   Documentation CI and independent scope review at the exact proposal head.
   Record the separate implementation and acceptance gates for each tranche.
