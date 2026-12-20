# F9 · Composable high-order Euler

Draft for discussion and inventory completion. Base
`613ff99af464d836fc80233e1d79e3c9beba3ca9`. This draft is not ready for
FREEZE. The [baseline audit](CONTRACTS-FV-EULER-HO-coverage-audit.md)
records the concrete routes and release-level refusal probes. Complete
the detailed inventory, scientific result map, experiments, tolerances
and resource budgets before submitting it for independent review.

## Principles compliance

Apply [geometry and physical boundary separation](../roadmap/PRINCIPLES.md#6-physical-boundary-conditions-and-discrete-boundary-realizations-are-different-layers)
and [certificate composition](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable).
Geometry owns stencil and quadrature data. A patch evaluates prescribed
physical data; a discrete realization consumes the final interior
quadrature trace. A state-providing realization delegates to the selected
fluid transfer. A direct realization provides a single signed transfer.
The same face iteration and scatter apply those two results. The tableau
composes forward visits and affine combinations using actual stage times.
Keep precision and trace encoding outside the arithmetic-polymorphic
interface. Preserve the accepted F6–F8 statements, binary64 operation
order of existing selections and historical replay formats.

## Block coverage

The records below describe groups to expand. They do not designate
individual combinations as accepted.

- Inventory: 613ff99af464d836fc80233e1d79e3c9beba3ca9, baseline audit and python3 .github/scripts/f9_baseline_inventory.py .
- Cases: F9-QUADRATURE, F9-STENCIL, F9-FACE, F9-TIME, F9-RADIAL, F9-BLEND, F9-REPLAY, F9-ORDER, F9-REFUSE-LIMITER
- Cover: F9-QUADRATURE | Blocks/HO ReconstructionContract and concrete positive weights | reconstruct the mean and verify the nodes and effective face traces
- Cover: F9-STENCIL | geometry supplies stencil with explicit patch closure | first and last cells, corners and oblique normals, refuse periodic wrap and missing samples
- Cover: F9-FACE | EulerFace preparation and EulerBoundary transfer through shared assembly | swap a compatible policy, verify actual coefficient and ledger, refuse a changed transfer
- Cover: F9-TIME | existing runTableau and stage safety composed with selected flux and closure | compare FE, SSPRK2 and SSPRK3 on compatible cases, refuse changed sample time
- Cover: F9-RADIAL | mean-preserving correction on ReconstructionSamples | active scaling, separate mean and nodal margins and check all affected nodes
- Cover: F9-BLEND | corrected single transfer per oriented face with joint cell budget | check cancellation and positivity on several incident limited faces, reject inconsistent factors
- Cover: F9-REPLAY | bind actual polynomial or verified regenerating data and realized transfers | audit 1D MUSCL and WENO, refuse altered polynomial coefficient or trace word
- Cover: F9-ORDER | shared solver on smooth and discontinuous initial data | four refinements, interior and boundary-adjacent errors, isolate space and time contributions
- Exclude: F9-REFUSE-LIMITER | a MUSCL slope limiter requires a MUSCL slope and cannot select a WENO nonlinear weight | reject the pair at decode

The detailed inventory must enumerate model, dimension, geometry,
boundary branch, selected numerical transfer and speed policy,
reconstruction and limiter, correction, tableau and applicable evidence.
Obligations must survive removing the same case from the declared catalog
and the tests. Expand the source-derived provider and consumer inventory
in both directions before comparing with the catalog or execution records.
Resolve geometry-specific joint constraints before counting dispositions.
Run the independent derivation before showing the submitted matrix to the
reviewer and repeat against actual dispatch before acceptance.

## Claims and hypotheses

Candidate scientific obligations for review:

1. Positive weights reproduce the executed reconstruction's cell mean.
   Include interior nodes and prove correspondence after any reported
   correction. Jensen's inequality then bounds the mean's entropy by the
   mean of the nodal entropies for admissible nodes.
2. A fixed-mean radial correction preserves the mean. Feasibility
   of the updated mean for its entropy budget is a separate premise.
   Rejection or a verified conservative correction is required when the
   mean violates the budget. At a physical boundary account for the
   actual outward entropy transport. Use the realized interior CFL and
   the applicable boundary-stage estimate.
3. Each blended transfer has one factor and contributes with opposite
   signs to its two cells or once to the owning boundary patch. Choose
   factors against the joint budget of all incident faces. An isolated
   per-face positivity check does not imply the complete updated cell is
   admissible.
4. Compose checked stages through the shared tableau. Record the
   numerical remainder on the means separately from the forward-stage
   nodal entropy estimate. A comparison with an exact PDE solution is
   outside these claims.

## Executable crosswalk and pins

Preserve the frozen entry points of `FVMain`, `FV2Main`,
`F7Driver`, `F8Driver` and the segmented verifier.
Start with `Blocks/HO/{Interfaces,ExecutedTransfers,Step,Tableau}`,
`EulerBoundary/{PhysicalCase,BoundaryExecution,StageExecution}` and
the `EulerFace` per-face preparation. Before updating dispatch,
bind the historical realized transfers and stage visits to the extended
implementation, including the prescribed SV25 pressure placement.
Identify the new bindings and amendments and record statement-level
coverage in the paired result map before freeze.

## Acceptance checks

Run the installed baseline examples and complete applicable joint tests
with real routes, declared stage clocks and exact candidate receipts.
Verify requested and realized methods, factors, balances and margins.
Use EPO Theorem 3.3, the weak mean budget, the nodal scaling step and
the time-composition result as separate obligations.
Use the bounded smooth tests to discriminate stencil closure and order.
Freeze the four refinements, time schedules, error quantities,
thresholds, upper verification precision and time and memory limits in
the completed proposal, before collecting final measurements.
