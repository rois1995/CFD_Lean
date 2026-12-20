# F9 · Composable high-order Euler

Draft for discussion and inventory completion. Base
`613ff99af464d836fc80233e1d79e3c9beba3ca9`. This draft is not ready for
FREEZE. The [baseline audit](CONTRACTS-FV-EULER-HO-coverage-audit.md)
records the concrete routes and release-level refusal probes. Complete
the detailed inventory, [draft result map](CONTRACTS-FV-EULER-HO-results.json),
experiments, tolerances and resource budgets before submitting it for independent review.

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

## Disposition of the five independent findings

Each row names an obligation that must appear in both the final scope and the
executed evidence. The checks are prospective.

| Finding | Required change and witness | Discriminating acceptance control |
| --- | --- | --- |
| Owner-only occurrence | F9-STENCIL and F9-FACE extend shared preparation at `HighOrderNative.Face` and the existing HO transfer contract. Each quadrature occurrence carries owner, optional neighbor, location, orientation and measure. A boundary callback has separate state and prescribed-transfer results. It evaluates the realized branch on the final owner trace at the actual stage time. The ledger consumes the applied transfer from the same scatter input. | Compare an interior face, far-field exterior state and direct pressure wall at oblique normals. Refuse wrong owner, missing quadrature occurrence, periodic seam at a physical patch, and a direct law reported as an exterior-state transfer. |
| Mean-reproducing samples | F9-QUADRATURE and F9-RADIAL use `HighOrderNative.Policy.scale` with a common cell factor after a verified mean identity. Make interior nodes part of the checked sample group. Check endpoint moments for graded MUSCL and the executed nonuniform WENO traces against their own weights, including one-sided closure. Scaling about an inadmissible mean cannot repair it. A mean outside budget must be conservatively corrected under a separate witness or refused. | Verify weighted moments before and after scaling in uniform, explicit-equal and graded cases. Include WENO with a failure at only an interior node and a negative coefficient mutation. |
| Selected rate and split witnesses | F9-FACE keeps the F7 face evidence distinct from the BLK-HO split obligations. At every used pair, bind the actual coefficient, orientation, full area and quadrature factor to the Rusanov transfer and rate contribution. Apply a valid one-sided split contract to the used coefficient or prove/check the concrete update with its stated guarantee. Report what is certified at direct laws, where a F7 two-state proof alone does not apply. | Distinguish legacy, checked endpoints, wave-bound and greedy on nonconstant data. Include a split obligation with a valid face record but insufficient stage evidence. Refuse exchanged coefficients and an altered quadrature factor. |
| Final entropy and transfer binding | F9-BLEND and F9-REPLAY replace no F8 binding. Add a binding for the result of reconstruction, branch evaluation and correction. Accumulate all incident corrections in the cell budget. A shared face has one applied flux and factor. Check balance, admissibility and the claimed entropy statement on updated means, including outward boundary transport and the temporal remainder. | Use asymmetrically constrained neighbors plus several active faces on one cell. Refuse a self-consistent patch ledger with a wrong mean update and a move of SV25 pressure into the energy term. |
| Schedules, legacy behavior and dependency windows | F9-TIME binds FE, SSPRK2 and SSPRK3 to their actual stage clocks and weights. Include prescribed fixed steps, CFL-fixed steps, CFL-fixed final time and CFL-adaptive final time where their stage contracts apply. Plan from the realized stage input where required. Preserve accepted native operation order, legacy fallback and the historical verification scope. Re-evaluate window dependency for each changed stencil, tableau or time schedule. | Replay a time-dependent boundary across a branch change, including the SSPRK3 half-step. Check exact legacy-word parity, distinguish checked endpoints from the default, and refuse a stage sample or old window with the wrong schedule or dependency radius. |

The initial joint census is reproducible with
`python3 .github/scripts/f9_baseline_inventory.py . --proposal-keys`.
It expands the audited geometry/branch families with the Lean scheme,
limiter, policy and tableau selectors and the four schedule forms.
Its 33,600 keys are cases to classify, including combinations for which
a geometry or stage witness is pending. The count is neither a list of
implemented combinations nor a proof that each geometry supports each
stencil. The omission regression removes one joint key from both lists
and expects the independent expansion to identify both gaps. Before
FREEZE complete the per-key dispositions and evidence assignments,
including refusal keys for violated joint constraints. Before ACCEPT
derive the inventory again from the candidate and compare with
actual dispatch and receipts.
