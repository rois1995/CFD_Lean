# F9 · Composable high-order Euler

Proposed scope on base `98f84d28d085af39997b4497ff01f4873f573c86`.
The historical source census stays pinned to `613ff99af464d836fc80233e1d79e3c9beba3ca9`.
The [architecture alignment](https://github.com/rois1995/CFD_Lean/pull/420)
changes contributor rules and coverage tooling. Verify source equivalence
with `git diff --exit-code 613ff99af464d836fc80233e1d79e3c9beba3ca9 98f84d28d085af39997b4497ff01f4873f573c86 -- CaseFile CFDLean FVMain.lean FV1DUnifiedDriver.lean FV2Main.lean`.
See the [baseline audit](CONTRACTS-FV-EULER-HO-coverage-audit.md), the
[result map](CONTRACTS-FV-EULER-HO-results.json), the
[joint acceptance matrix](CONTRACTS-FV-EULER-HO-matrix.json) and the
[experimental protocol](CONTRACTS-FV-EULER-HO-experiments.md).
The [planning update](CONTRACTS-FV-EULER-HO-schedule.md) records the historical and forecast times.
The proposal requests an independent FREEZE. Statements and bindings
become accepted only through the prescribed independent gates.

## Principles compliance

Apply [geometry and physical boundary separation](../roadmap/PRINCIPLES.md#6-physical-boundary-conditions-and-discrete-boundary-realizations-are-different-layers)
and [certificate composition](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable).
Geometry owns stencil and quadrature data. A patch evaluates prescribed
physical data; a discrete realization consumes the final interior
quadrature trace. A state-providing realization delegates to the selected
fluid transfer. A direct realization provides a single signed transfer.
The same face iteration and scatter apply those two results.
Follow the sequencing for [non-uniform 1D geometry](../roadmap/SEQUENCING.md#3-non-uniform-fixed-1d-finite-volume),
[physical boundaries](../roadmap/SEQUENCING.md#6-boundary-condition-framework),
[admissibility](../roadmap/SEQUENCING.md#7-positivity--admissibility-framework),
[geometry-aware reconstruction](../roadmap/SEQUENCING.md#8-geometry-aware-multidimensional-gradients-and-reconstruction)
and [run provenance](../roadmap/SEQUENCING.md#14-run-provenance-output-and-deterministic-reference-mode). The tableau
composes forward visits and affine combinations using actual stage times.
Keep precision and trace encoding outside the arithmetic-polymorphic
interface. Preserve the accepted F6–F8 statements, binary64 operation
order of existing selections and historical replay formats.

## Block coverage

The following IDs identify theorem and evidence groups. The
machine-readable matrix assigns the groups to each independently enumerated
joint configuration. Every enumerated configuration is an implementation
obligation under the applicable guards. The groups share claims and
acceptance expectations; any compatible combination still needs an
executed receipt.

- Inventory: 98f84d28d085af39997b4497ff01f4873f573c86, baseline audit on 613ff99af464d836fc80233e1d79e3c9beba3ca9 and python3 .github/scripts/f9_baseline_inventory.py . --classify and --periodic-line-provider-keys
- Cases: F9-QUADRATURE, F9-STENCIL, F9-FACE, F9-TIME, F9-RADIAL, F9-BLEND, F9-REPLAY, F9-ORDER, F9-WINDOW, F9-LINE-PROVIDERS, F9-REFUSE-LIMITER
- Cover: F9-QUADRATURE | Blocks/HO ReconstructionContract and concrete positive weights | reconstruct the mean and verify the nodes and effective face traces
- Cover: F9-STENCIL | geometry supplies stencil with explicit patch closure | first and last cells, corners and oblique normals, refuse periodic wrap and missing samples
- Cover: F9-FACE | EulerFace preparation and EulerBoundary transfer through shared assembly | swap a compatible policy, verify actual coefficient and ledger, refuse a changed transfer
- Cover: F9-TIME | existing runTableau and stage safety composed with selected flux and closure | compare FE, SSPRK2 and SSPRK3 on compatible cases, refuse changed sample time
- Cover: F9-RADIAL | mean-preserving correction on ReconstructionSamples | active scaling, separate mean and nodal margins and check all affected nodes
- Cover: F9-BLEND | corrected single transfer per oriented face with joint cell budget | check cancellation and positivity on several incident limited faces, reject inconsistent factors
- Cover: F9-REPLAY | bind actual polynomial or verified regenerating data and realized transfers | audit 1D MUSCL and WENO, refuse altered polynomial coefficient or trace word
- Cover: F9-ORDER | shared solver on smooth and discontinuous initial data | four refinements, interior and boundary-adjacent errors, isolate space and time contributions
- Cover: F9-WINDOW | preserve F8 window semantics and refuse the historical window on F9 | check the pinned F8 FE window and reject measurement under f9-stage-v1
- Cover: F9-LINE-PROVIDERS | uniform, geometric, explicit widths and mapped input reach the existing uniform or explicit-width periodic Euler provider | independently check realised mesh and replay each producer and width class, reject an omitted member or wrong mesh
- Exclude: F9-REFUSE-LIMITER | a MUSCL slope limiter requires a MUSCL slope and cannot select a WENO nonlinear weight | reject the pair at decode

The generated inventory enumerates model, dimension through its geometry,
boundary branch, selected numerical transfer and speed policy,
reconstruction and limiter, correction, tableau and applicable evidence.
Obligations must survive removing the same case from the declared catalog
and the tests. Expand the source-derived provider and consumer inventory
in both directions before comparing with the catalog or execution records.
Resolve geometry-specific joint constraints before counting dispositions.
Run the independent derivation before showing the submitted matrix to the
reviewer and repeat against actual dispatch before acceptance.

### Grouped periodic line producers

The decoder and resolver distinguish uniform, geometric, explicit widths
and mapped grading. The driver joins the last three after producing the
realized width array. Test the implicit uniform provider once per
reconstruction and report profile. Test each explicit producer with
equal widths and unequal widths, with first order, MUSCL and WENO and
the applicable report profiles. For example, geometric uses ratio one
and a positive ratio different from one, explicit uses positive
normalized arrays, and mapped uses the identity and a strictly
increasing endpoint-preserving nonlinear map. The numerical and replay
obligations of the existing geometry keys still apply. Grouping follows
only because subsequent numerical dispatch consumes the realized widths
rather than the generator parameter. Show that swapping a generator
which resolves to the same widths preserves the kernel geometry and
the applicable numerical operations.

Generate the member IDs with `--periodic-line-provider-keys` from the
schema, resolver, driver and existing numerical profile axes. Compare
them with both the declared and executed member IDs, including when a
member is removed from both lists while its group survives. Each
native receipt binds the request digest, producer route, realized width
words and mesh identity, proof mode and binary, and a verified replay.
Check the realized widths independently and verify the equal/unequal
classification. Reject unsupported producer fields, invalid geometry
for each explicit producer, and reuse of a receipt for a different
producer case. The finite-volume evidence required for acceptance uses
the installed executable, with independent recipient checks.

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
Use the hypotheses and planned bindings specified in the paired result
map. A change to an accepted statement still requires an amendment.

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
| Schedules, legacy behavior and dependency windows | F9-TIME binds FE, SSPRK2 and SSPRK3 to their actual stage clocks and weights. Include prescribed fixed steps, CFL-fixed steps, CFL-fixed final time and CFL-adaptive final time where their stage contracts apply. Plan from the realized stage input where required. Preserve accepted native operation order, legacy fallback and the historical verification scope. Refuse a historical window request on F9 regardless of its stencil or tableau. | Replay a time-dependent boundary across a branch change, including the SSPRK3 half-step. Check exact legacy-word parity, distinguish checked endpoints from the default, and refuse a stage sample or old window with the wrong schedule or dependency radius. |

The initial joint census is reproducible with
`python3 .github/scripts/f9_baseline_inventory.py . --proposal-keys`.
It expands the audited geometry/branch families with the Lean scheme,
limiter, policy and tableau selectors and the four schedule forms.
Run `--classify` for the acceptance inventory. It currently expands
to 63,072 adapter keys, 56 available historical evidence keys,
47 premise-violated refusal keys and 41,472 F12 prerequisites under
the [checked polygon amendment](CONTRACTS-FV-EULER-HO-indexed-first-order.md).
Availability here refers to the published historical route under
its accepted hypotheses. Each key carries an evidence version.
Historical F6 segments, MD64 and F7/F8 verifiers stay on their
own routes. Refuse replacing any of those historical replays
with F9 evidence or using one for an F9 stage. Expanding keys
does not create proofs or tests. The CI check deletes an actual
refusal key together from the declared catalog and executed refusal
IDs, and expects the independent source inventory to detect both
gaps. Run the same check for positive keys when binding the real
installed evidence. Before ACCEPT derive the inventory again
from the actual candidate and investigate any additional or
disappeared provider or consumer.

### Joint guards and disposition rules

- First order has no independent MUSCL slope, WENO weight or nontrivial
  correction. Refuse an inappropriate slope selector or explicit
  `epo`, `blend` or `check` on first order at decode. First order
  uses the uncorrected path. Pair a correction selector with
  both MUSCL and WENO and with every admitted geometry and tableau.
  The existing raw Euler `check` remains distinct from radial scaling,
  blending and legacy fallback. An explicit `check` must check the
  actual selected raw samples and refuse an inadmissible one. Refuse a
  case requesting incompatible correction modes simultaneously.
- Periodic sheared and graded bounded views are included for assessment
  through the available geometric capabilities. Their current model or
  decoder restrictions are not exclusions. Use paired equal-width and
  graded cases to identify actual metrics and stencil moments before
  certifying dispatch.
- Uniform and graded line MUSCL require oriented neighbor or one-sided
  samples and nonzero geometric differences. Keep the implicit uniform
  Barth–Jespersen spelling and MC alias on that legacy path. Use the
  actual geometric Barth–Jespersen factor on a new path only with an
  explicit selection and witness. Indexed sheared MUSCL must use its
  physical distances and offset vectors; a rectangular factor formula
  does not establish a geometric slope. Require rank for affine
  recovery. Refuse degenerate stencils. Record a requested compatible
  limiter as open if the necessary adapter is absent at the base.
- WENO requires the appropriate width-aware normal and transverse
  moment systems and positive mean reproduction after boundary closure.
  For structured indexed geometries recover and verify the actual
  matching coordinate charts and shared incidences. Use affine metrics
  for a sheared chart where the required moments hold. A cell layout
  without the required chart or a uniquely determined admissible
  stencil must be refused for that reconstruction. Keep general
  indexed geometry on its valid first-order route. Checked triangular,
  nonaffine and mixed polygon stages use the shared first-order geometry
  witness with copy-owner and compatible physical-v2 boundary laws.
  Preserve the historical indexed execution. New nonstructured
  high-order reconstruction providers remain F12 prerequisites.
  For structured rectangles or sheared quadrilaterals meeting the
  required chart or geometric stencil hypotheses, the corresponding
  MUSCL and WENO adapters remain in F9. No automatic WENO-to-first fallback is permitted on
  missing stencil inputs.
- Direct wall and open branches do not consume a two-state Euler face
  selector. An interior or state-based boundary face uses the requested
  compatible speed. For fixed historical reflected Rusanov the boundary
  effective pressure and coefficient are wall-specific. Require positive
  effective pressure and enforce impermeability. In the mixed physical
  case do not relabel an unchanged direct transfer as a proof of speed
  policy dispatch. A test of such a combination must activate a
  two-state face as well, unless the case explicitly documents an empty
  selector domain. In a far-field pair require the F7 hypotheses on the
  actually sampled states and normal, including the wave-domain gamma
  and no-vacuum conditions when that proof is requested.
- For CFL schedules, apply the effective rate of the first visit to
  the common planner and verify each later visit with its realized
  rate. A fixed-step plan refuses a failing later visit. For the F9
  adaptive schedule use the existing planning rule and refuse the
  attempted step on a failing later visit without silently clipping or
  advancing the clock. A later proposal can add verified retry. An
  adaptive step-count request is outside the schedule contract.
- Other Euler flux families, new integrators, geometry views, cumulative
  arithmetic reports and PDE bounds remain separate providers identified
  in the matrix. That list does not remove a compatible combination of
  existing blocks. Burgers and advection retain the applicable generic
  layers and historic checks; Euler-only thermodynamics and open laws
  are refused for scalar states.

## Public case and replay interface

Use the existing compiled `fv1d` and `fv2d` case readers, geometry
selection and `--output DIR`. Select the new path with
`scheme.correction = "epo"` or `"blend"`, or request
`evidence.kind = "f9-stage-v1"` for its uncorrected comparison.
Keep an omitted correction and omitted F9 evidence on the existing
accepted dispatch. In a physical case use
`boundary_condition.kind = "euler-physical-v2"` for the extended
trace semantics. Require the explicit `evidence.kind = "f9-stage-v1"`
on a v2 physical case, including a case with no correction. A v2
case without that evidence is refused before execution for every
reconstruction or correction. The v1 schema refuses a new F9
correction or evidence selector and preserves the historical commands. Version the
saved output because v1 has neither quadrature occurrences nor raw and
applied transfers. Reuse patch laws and all shared execution layers
across both versions.

Reuse the existing reconstruction, limiter and speed option spellings.
For the extended route `scheme.flux` may explicitly select
`"rusanov"`. Time with both `dt` and `steps` is prescribed fixed
spacing in time; otherwise the existing CFL-fixed and CFL-adaptive
forms apply. The requested CFL target is a planner bound only.
Every explicit EPO stage still has to meet its cellwise subcell
condition before receiving that guarantee. Giving competing time specifications is invalid. The
same geometry must supply cell volume, oriented face areas and sample
points. New records have option IDs, effective dispatch at each stage,
correction factor and cause, realized stage time and trace ownership.
Include effective polynomial information or its regenerating inputs,
initial and step-state words, and the applied component and entropy
ledger. Bind the report to both input bytes and actual binary digest.
Emit explicit refused, inconclusive and resource-limited outcomes.

The proposed installed command pair for each positive row is

```sh
"$install_dir/bin/fv1d" --case "$case_file" --output "$run_dir"
"$install_dir/bin/fv1d" --case "$case_file" --f9-verify "$run_dir"
```

Use `fv2d` for the planar and indexed cases. Bind each row to the
certificate and to separate categorical refusal tests before accepting
the implementation. The verifier may invoke an installed helper for
interval work through the same command. It must not depend on Lean,
source files or the research repositories at installation time. The
positive status must match the row's guarantee. An unsupported
certificate request may fail explicitly and does not stand in for
executing a required applicable route.
