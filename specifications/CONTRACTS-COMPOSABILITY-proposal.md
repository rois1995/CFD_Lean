# Executable finite-volume block compatibility and guarantee inventory

Freeze the contract for the first composability workstream at develop baseline
`b0553dcc230fae0621895813d3927d11ebd17371`. The
[paired result map](CONTRACTS-COMPOSABILITY-results.json) binds the inventory,
compatibility checks and native controls. Implementation proceeds under
[standing authorization](../reviews/Standing_Authorization.md) after an
independent freeze.

The already accepted [BLK](../reviews/CONTRACTS/BLK-Acceptance.md),
[BLK-HLLX](../reviews/CONTRACTS/BLK-HLLX-Acceptance.md),
[BLK-HO](../reviews/CONTRACTS/BLK-HO-Acceptance.md) and
[FP3-RUN](../reviews/CONTRACTS/FP3-RUN-Acceptance.md) records retain their
existing scopes and revisions. The [C3 closure audit](../reviews/CONTRACTS/C3-Closure-Audit.md)
and [C4 acceptance](../reviews/CONTRACTS/C4-Acceptance.md) supply the shared
dispatch and substitution evidence.

## Principles compliance

| Principle | Application |
| --- | --- |
| [1. Statements and checked proofs](../roadmap/PRINCIPLES.md#1-the-trusted-object-is-the-formal-statement-and-checked-proof) | Compare exact theorem bindings, audit evidence and the original acceptance records. |
| [2. Separate numerical layers](../roadmap/PRINCIPLES.md#2-separate-pde-semantics-discretization-execution-and-machine-arithmetic) | Record model, geometry, reconstruction, flux, tableau and evidence as independent axes. |
| [4. Mesh and field](../roadmap/PRINCIPLES.md#4-keep-mesh-and-field-conceptually-distinct) | Select geometry through the production case decoder. Weakness or failure of a particular state is a separate outcome. |
| [5. Geometry](../roadmap/PRINCIPLES.md#5-geometry-is-data-with-explicit-validity-assumptions) | Keep the positive-measure periodic and prescribed indexed geometries and their applicability conditions explicit. |
| [6. Boundaries](../roadmap/PRINCIPLES.md#6-physical-boundary-conditions-and-discrete-boundary-realizations-are-different-layers) | Record periodic closure, prescribed exterior traces and copy-owner realization separately. |
| [7. Composable certificates](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable) | List each checker and the hypotheses required when substituting a flux, limiter or tableau. |
| [8. Conservation and admissibility](../roadmap/PRINCIPLES.md#8-conservation-and-admissibility-are-first-class-global-invariants) | Keep weighted periodic conservation, exterior-transfer balance and conditional stage admissibility distinct. |
| [9. Geometry-aware reconstruction](../roadmap/PRINCIPLES.md#9-reconstruction-and-gradients-are-geometry-aware-components) | Record the supported mesh selectors, including the differing one- and two-dimensional Barth–Jespersen routes. |
| [10. Time evolution](../roadmap/PRINCIPLES.md#10-time-evolution-is-more-general-than-one-fixed-explicit-step) | Exercise the production FE, SSPRK2 and SSPRK3 tableaus and the indexed explicit and CFL schedules within scope. |
| [11. Exact-real and Float claims](../roadmap/PRINCIPLES.md#11-exact-real-floating-point-and-optimized-results-are-different-claims) | Retain separate conditional exact-real guarantees, eligible machine methods and issued native evidence. |
| [12. Reference mode](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added) | Retain the C2m byte pins and the existing exact-rational replay oracles and compare the normal compiled drivers against them. |
| [14. Provenance](../roadmap/PRINCIPLES.md#14-a-formally-meaningful-run-needs-provenance) | Keep excluded-route reasons, the exact checkout, input and executable digests, and issued request results in the CI report. |
| [16. Stress tests](../roadmap/PRINCIPLES.md#16-stress-test-abstractions-with-concrete-milestones) | Exercise block substitutions, incompatible selectors, insufficient certificate scope and deliberate inventory drift. |
| [17. Capability instances](../roadmap/PRINCIPLES.md#17-new-equation-systems-enter-through-capabilities-not-solver-clones) | Use the existing Burgers and Euler model instances and their normal dispatch. |
| [18. Backend precision](../roadmap/PRINCIPLES.md#18-arithmetic-precision-belongs-to-the-execution-backend) | Check captured binary64 words and retain the existing precision, backend, compiler and qualification boundaries. |

Follow the sequencing for [model capabilities](../roadmap/SEQUENCING.md#5-extensible-pde--physical-model-capability-architecture),
[arithmetic](../roadmap/SEQUENCING.md#13-e1--machine-arithmetic) and
[run provenance](../roadmap/SEQUENCING.md#14-run-provenance-output-and-deterministic-reference-mode).
The work adds an inventory and executable checks over the existing
[CaseFile decoders](../CaseFile/), [shared kernel](../CFDLean/Exec/FV/Kernel.lean),
[mesh](../CFDLean/Exec/FV/Mesh.lean) and [time tableau](../CFDLean/Exec/FV/Tableau.lean).
The following production bindings are reused.

| Route | Reused instances, mesh view and arithmetic |
| --- | --- |
| 1D Burgers Rusanov | [`burgersPhysics`](../FV1DUnifiedDriver.lean) uses the legacy Burgers model and `Periodic1D.mesh`. The `uniformBurgers` profile is used for implicit uniform first order and MUSCL. The `gradedBurgersMUSCL` profile is used for MUSCL on every explicit view (`geometric`, `widths` and `map`). The other cases use `fv1d`. |
| 1D Burgers HLL | [`burgersHLLPhysics`](../FV1DUnifiedDriver.lean) uses the HLL line transfer, the periodic line mesh, and the `canonical` profile. |
| 1D Euler | [`eulerPhysics`](../FV1DUnifiedDriver.lean) uses the Euler Rusanov model, conserved coordinates, the periodic line mesh and the `fv1d` profile. |
| 1D reconstructed-domain guard | [`uniformHoPhysics`](../FV1DUnifiedDriver.lean) shares the line mesh and existing high-order preparation. It lifts using `uniformBurgers`, uses the respective Burgers or Euler transfer profile, then runs the stored transfer scatter and canonical `advanceFV`. |
| 2D periodic Burgers and Euler | [`FV2Driver.burgersPhysics`, `directionalBurgersPhysics`, `periodicHLLPhysics`](../FV2Burgers.lean) and [`periodicRun`](../FV2Main.lean) use the generated indexed periodic view, diagonal Burgers or conserved Euler transfers, the existing periodic and indexed reduction order, and canonical stored-transfer updates where selected. Directional MUSCL, Cartesian WENO and the reconstructed-domain guard preserve their existing trace, quadrature and rate paths. These routes use their existing 2D routines without selecting a legacy 1D profile. |
| 2D indexed triangles | [`indexedRun`](../FV2Main.lean) and [`indexedBurgersPhysics`](../FV2Burgers.lean) use `Indexed2D.mesh` and the ordered `Fixed2D` transfer and advance routines with prescribed Burgers exterior values or Euler copy-owner traces. |

The periodic routes keep `feTableau`, `ssprk2Tableau` and `ssprk3Tableau`.
Indexed CFL runs reuse the FE tableau and the explicit indexed benchmark runs
one existing Forward Euler update per step. The [kernel profiles](../CFDLean/Exec/FV/Kernel.lean)
preserve ordered scatter or periodic gather, the profile-specific slope scaling,
and the order of the measure division relative to the timestep multiplication.
The [C2m legacy byte pins](../evidence/CONTRACTS/c2m-legacy-replay.json) and
[legacy replay](../benchmarks/ReviewCases/contracts_manifest_replay.py)
remain the byte comparison for the covered cases. The scope introduces no new
model, mesh, trusted statement or generic-layer implementation.

## Claims and hypotheses

### COMP-STATE — Inventory and review status

Reconcile the current solver routes and accepted bindings with the roadmap.
Record the distinction between an implemented configuration, an accepted
exact-real claim, a qualified executable or machine method, and an issued
run result. Keep the existing accepted HLLX record and distinguish the
original FP3 development qualification from production distribution. Each
source records whether an independent reviewer or the repository owner
accepted its scope. BLK, C4 and FP3-RUN record independent acceptance.
BLK-HLLX and BLK-HO record owner acceptance and their separate independent
contract freezes. Archive or candidate records retain their stated status.

### COMP-MATRIX — Supported and excluded configurations

Publish a versioned, machine-readable compatibility inventory for Burgers
and ideal-gas Euler in one and two spatial dimensions. Use these finite
selection axes.

| Axis | Covered values |
| --- | --- |
| Mesh and boundary | Implicit uniform (`uniform`), explicit equal widths (`widths`), and representative nonuniform `geometric`, `widths` and `map` periodic lines. Periodic Cartesian and sheared grids. Indexed triangles with prescribed Burgers data or Euler copy-owner data. |
| Reconstruction | First order, MUSCL and WENO-JS5. |
| MUSCL limiter | Omitted default, `none`, `minmod`, `mc`, `superbee`, `vanleer`, `vanalbada` and `barth-jespersen` where the decoder admits them. |
| Flux selection | Omitted default, explicit Rusanov and explicit Burgers HLL. Record the selected flux separately from its case-file spelling. |
| Time | FE, SSPRK2 and SSPRK3. Include an explicit indexed FE step and representative fixed and adaptive CFL schedules on admitted routes. |
| Reconstructed domain | Absent, check and scale. Burgers bounds and Euler admissibility are separate parameters for the selected guard. |

Every row or named exclusion group identifies its selector, fixture and
decoder or driver outcome. The inventory must cover all listed axis values,
including invalid combinations such as HLL with Euler or reconstruction,
explicit Euler flux selection, sheared Euler and directional limiters on
sheared grids, reconstruction on the indexed route, SSP on indexed meshes,
and incompatible reconstructed-domain modes. Treat a limiter as an axis only for MUSCL and record the selected operator
separately from its spelling. Omission selects `none`. In 1D
`barth-jespersen` requires the implicit-uniform grading, selects the MC
operator in the native route, and suppresses legacy refinement IDs and
certificate requests on that case-file route. The 2D Barth–Jespersen mode
uses its own reconstruction and accepts the sheared Burgers selection. Fix a regularization for the WENO fixtures, since the
schema validates its positive value independently. Representative cases
use finite data, positive measures and applicable boundary conditions.
Use small periodic stencils with at least six cells per direction and the
repository's two-triangle indexed geometry. The existing four-cell MUSCL
and FP3 demonstrations below retain their original sizes and positive step
counts. Include concrete refusals for indexed boundary spellings that
disagree with the model, upper CFL caps above one on guarded routes, and
ineligible explicit-width reconstructed-domain requests. Geometry fixtures
cover each grading spelling; equal widths still select the explicit view.

For each admitted family, record conservation, invariant domain, entropy and
machine evidence independently. A conditional guarantee must cite a particular
accepted result and its applicable hypotheses. Distinguish periodic
conservation from indexed balance with physical boundary transfer. The entropy value is `no-route-level-accepted-entropy` on every covered
family, including indexed, HLL and guarded paths. The B4-S result
`CFDLean.Burgers.Rusanov.cell_entropy_inequality` concerns the semidiscrete
1D Rusanov reference operator with positive width. Record it as upstream
context outside the run-guarantee rows. No covered family claims fully
discrete entropy in this inventory. Populate machine eligibility from the accepted
checker scopes. An accepted real theorem alone supplies no machine evidence.
An issued result requires the observed native manifest for the selected run.

An exclusion is accompanied by a concrete negative case or a rejected
guarantee request. If a valid case can lose a guarantee through a stage
failure or another premise, the inventory represents that condition without
reclassifying the flux or geometrical route as unsupported. Scope is limited
to the listed configurations and claims accepted at the baseline.

### COMP-DRIVER — Agreement with decoders, drivers and accepted bindings

Use the canonical case-file entry points to check selection. Link the
inventory to the audited proof bindings and compare representative native
manifests for each admitted family. Each geometry family, model and
reconstruction has positive checks and targeted negative checks. Cover
each flux and tableau on the supported routes and rejected combinations
for every exclusion group. A representative native case must exercise at
least one actual positive timestep before it supplies an execution claim.

CI compares the matrix with the accepted result maps, applicable catalog
entries and the observed `exact_real_refinement`, `exact_real.statements`
and method statuses from the drivers where emitted. Normalize manifests to
selector metadata, applicable IDs and fully qualified statements, and
qualified or issued method dispositions and reasons. Preserve request and
build digests as run evidence outside that normalized comparison. Exclude
revision, executable hash, argument paths and timings from the comparison.
An accepted theorem missing from its expected selector or a declaration
with catalog status `candidate` claimed as accepted fails the check. Include
mutations that remove a known guarantee, add a candidate or unsupported
guarantee and change a supported selector. Confirm independently that the
canonical decoder and driver produce the expected selectors and outcomes.
Keep existing raw statement pins and comparator targets unchanged.

### COMP-REPLAY — Representative substituted paths

Run the existing nonconstant four-cell periodic uniform Burgers MUSCL van
Leer SSPRK3 [multi-block demo](../benchmarks/ReviewCases/contracts_multi_block_replay.py)
through compiled `fv1d`. Check one positive step, two interval prefixes,
exact weighted balance and the interval disposition against the retained
rational oracle. Check an explicit Euler flux selection through the real
case-file driver and require a refusal before output.

Reuse the original four-cell, four-step first-order SSPRK3 FP3 inputs,
oracle, quantitative request and isolated qualification fixture. The
request uses the existing amplitude envelope, timestep cap, maximum steps
and exact error budget from the replay. Run that identical populated
request against the first-order fixture with its temporary matching
SSPRK3 record and then against the same case with MUSCL van Leer. Require
first order to issue and MUSCL to report `path-unavailable` with no
certificate. Check the same FP3 request and a Burgers interval request
on first-order HLL and require `requires-rusanov-flux`, with no results
issued. Check all five prefixes, including prefix zero, for both internal
and external shadow producers through the existing first-order replay.
Compare saved words and weighted L1 bounds with the retained
exact-rational oracle.

The reusable [Lean verification job](../.github/workflows/lean-verification.yml)
already runs the multi-block demo in the verifier. The driver-and-replay
work package adds a required composability step to the non-documentation
Integration job (including stacked PR targets) and the release job.
The new `benchmarks/ReviewCases/composability_fp3_replay.py` adapter calls
the existing [FP3 native replay](../benchmarks/ReviewCases/fp3_run_native_replay.py)
entry point `replay` in a temporary directory, retaining every original
control and both original shadow producers. The adapter locates the
captured internal-producer request bytes by the returned request digest.
It uses those exact bytes, the original `fixture("ssprk3")` input
and the sandbox-only record emitted by the original replay, checked against
the returned qualification digest. The original first-order result from
that replay is the accepted control. The adapter changes the reconstruction
and limiter for the MUSCL refusal and the flux for the HLL refusal.
The HLL run requests the interval method already present in those same
bytes. The adapter checks both refused dispositions in the emitted
manifest and no reported prefixes.

The new adapter repeats only the OS mount setup for the two additional
compiled runs. This test harness exception uses bubblewrap with a read-only
root, an isolated `/usr/share`, the temporary case work directory and a
read-only bind of the original FP3 fixture record. The original replay
owns generation of the record and request, compiler and GDB observations,
the numerical oracle and every existing rejection check. Reuse
`fixture`, `digest` and `require` from the existing replay helpers.
Keep `fp3_run_native_replay.py`, `fp3_ssprk3_oracle.py`,
`FV1DUnifiedDriver.lean` and the `fp3-native-replay` job in
`.github/workflows/fp-verification.yml` byte-for-byte unchanged. Retain all
other existing qualification pins. The isolated record applies to that
test build inside the replay sandbox. Its digest and binary differ from
the independently accepted historical development build. Production
qualification and distribution are outside this work package.

## Executable crosswalk and pins

| Evidence source | Role |
| --- | --- |
| [Schema v1](../CaseFile/Schema.lean), [periodic v2](../CaseFile/Planar.lean), [indexed v2](../CaseFile/Indexed.lean) | Selector and unsupported-combination checks |
| [fv1d](../FVMain.lean) and [fv2d](../FV2Main.lean) | Actual execution paths, emitted metadata and runtime refusals |
| [Catalog](../catalog/theorems.json), [raw theorem types](../evidence/raw-types.json), [kernel inventory](../evidence/verification.json) and the BLK, BLK-HLLX and BLK-HO result maps | Catalog acceptance, declaration binding and exact-type traceability |
| [C4 result map](CONTRACTS-C4-results.json) and [verifier](../scripts/verify.py) | Compare accepted C4 bindings directly with the audited raw types and the ten map-local SHA-256 pins |
| [FP3 map](CONTRACTS-FP3-results.json), [FP3 run map](CONTRACTS-FP3-run-amendment-results.json) and [floating-point comparators](../fp/comparator/) | Track comparator-pinned statements, capture crosswalks and the independently accepted build outside the global raw type pin |
| [Compiled multi-block replay](../benchmarks/ReviewCases/contracts_multi_block_replay.py), [FP3 native replay](../benchmarks/ReviewCases/fp3_run_native_replay.py) and [FP3 SSPRK3 oracle](../benchmarks/ReviewCases/fp3_ssprk3_oracle.py) | Native control reuse and independent rational comparisons |

Keep the accepted proof sources, raw type pin, and existing challenge
statements. Tests may consume the compiled production drivers and
selections. Do not copy their numerical operators into the inventory.
No new theorem, axiom, error certificate, entropy claim, solver fork,
accepted mesh class or distribution qualification is introduced.

## Acceptance checks

- Reconcile the roadmap with the baseline. Verify catalog-backed declarations
  against the accepted catalog and exact audit pins, C4 against its ten map-local
  SHA-256 pins and the Lean audit, and FP3 against its floating-point comparator
  pins and accepted capture bindings, as stated in the crosswalk.
- Run the compatibility checker against the compiled normal entry points.
  Emit the exact checkout, fixture list, observed selectors, relevant
  manifests and the counts of supported and excluded classes. Each
  accepted family and each exclusion group has an executed control.
- Require the intentional missing and overstated guarantee controls and
  at least one selector drift control to be rejected by CI.
- Preserve the existing native regression and comparator inputs. Run the
  Burgers MUSCL and original FP3 controls described above.
- Check the complete workstream diff, all staged PR checks and the exact
  cumulative candidate with an independent reviewer. The freeze record
  identifies the reviewed proposal SHA and its result-map bytes.
