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

Use the [separation of arithmetic and methods](../roadmap/PRINCIPLES.md#2-separate-pde-semantics-discretization-execution-and-machine-arithmetic),
[geometry assumptions](../roadmap/PRINCIPLES.md#5-geometry-is-data-with-explicit-validity-assumptions),
[boundary layers](../roadmap/PRINCIPLES.md#6-physical-boundary-conditions-and-discrete-boundary-realizations-are-different-layers),
[composable certificates](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable),
[global invariants](../roadmap/PRINCIPLES.md#8-conservation-and-admissibility-are-first-class-global-invariants)
and [provenance](../roadmap/PRINCIPLES.md#14-a-formally-meaningful-run-needs-provenance).
Keep exact-real claims, qualified machine methods and issued evidence
separate. Reuse the production model, mesh, reconstruction, flux and tableau
bindings without creating new mathematical operators or an alternate solver.
Follow the [sequencing for model capabilities](../roadmap/SEQUENCING.md#5-extensible-pde--physical-model-capability-architecture),
[arithmetic](../roadmap/SEQUENCING.md#13-e1--machine-arithmetic) and
[run provenance](../roadmap/SEQUENCING.md#14-run-provenance-output-and-deterministic-reference-mode).

The work adds an inventory and executable checks over existing interfaces.
Its controls use the same [CaseFile decoders](../CaseFile/), [shared kernel](../CFDLean/Exec/FV/Kernel.lean),
[mesh](../CFDLean/Exec/FV/Mesh.lean) and [time tableau](../CFDLean/Exec/FV/Tableau.lean)
as the drivers. There are no new models, meshes, trusted theorem statements
or alternate lift, reconstruction, transfer, scatter or time definitions.

## Claims and hypotheses

### COMP-STATE — Inventory and review status

Reconcile the current solver routes and accepted bindings with the roadmap.
Record the distinction between an implemented configuration, an accepted
exact-real claim, a qualified executable or machine method, and an issued
run result. Keep the existing accepted HLLX record and distinguish the
original FP3 development qualification from production distribution.

### COMP-MATRIX — Supported and excluded configurations

Publish a versioned, machine-readable compatibility inventory for Burgers
and ideal-gas Euler in one and two spatial dimensions. Use these finite
selection axes.

| Axis | Covered values |
| --- | --- |
| Mesh and boundary | Implicit uniform, explicitly uniform and a nonuniform graded periodic line. Periodic Cartesian and sheared grids. Indexed triangles with prescribed Burgers data or Euler copy-owner data. |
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
and incompatible reconstructed-domain modes. Treat a limiter as an axis
only for MUSCL. Fix a regularization for the WENO fixtures, since the
schema validates its positive value independently. Representative cases
use finite data, positive measures and applicable boundary conditions.
Use small periodic stencils with at least six cells per direction and the
repository's two-triangle indexed geometry.

For each admitted family, record conservation, invariant domain, entropy and
machine evidence independently. A conditional guarantee must cite a particular
accepted result and its applicable hypotheses. Distinguish periodic
conservation from indexed balance with physical boundary transfer. Distinguish
fully discrete scalar entropy, semidiscrete or interface evidence, and
out-of-scope guarantees. Populate machine eligibility from the accepted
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

CI must fail when an expected accepted binding is absent, a row changes
its supported selector or observed manifest, or an exact-real or machine
guarantee is missing or overstated. Include controls that remove a known
guarantee and add one outside the scoped evidence. Use the actual decoder
and produced run status as independent observations. Keep existing raw
statement pins and comparator targets unchanged.

### COMP-REPLAY — Representative substituted paths

Run a nonconstant periodic uniform Burgers MUSCL van Leer SSPRK3 fixture
through compiled `fv1d`. Check a common final time or a fixed positive
step count, weighted balance, and the disposition of requested interval
and first-order FP3 evidence. The first-order FP3 request on MUSCL must
report the scoped rejection or unavailable reason rather than issue a
certificate. Check the Euler flux refusal through its real case-file entry
point.

Reuse the original first-order SSPRK3 FP3 inputs, oracle and qualification
checks. Check all five prefixes, including prefix zero, for both internal and
external shadow producers through the existing first-order replay. Compare
saved words and weighted L1 bounds with the retained exact-rational oracle.
Keep the existing FP3 fixture and accepted native qualification boundary.
A normal build may demonstrate the established unavailable state for an
unqualified a priori request. Its evidence is separate from the qualified
FP3 native replay.

## Executable crosswalk and pins

| Evidence source | Role |
| --- | --- |
| [Schema v1](../CaseFile/Schema.lean), [periodic v2](../CaseFile/Planar.lean), [indexed v2](../CaseFile/Indexed.lean) | Selector and unsupported-combination checks |
| [fv1d](../FVMain.lean) and [fv2d](../FV2Main.lean) | Actual execution paths, emitted metadata and runtime refusals |
| [Raw theorem types](../evidence/raw-types.json), [kernel inventory](../evidence/verification.json) and accepted result maps | Accepted declaration and exact-type traceability |
| [Compiled multi-block replay](../benchmarks/ReviewCases/contracts_manifest_replay.py) and [FP3 SSPRK3 oracle](../benchmarks/ReviewCases/fp3_ssprk3_oracle.py) | Native control reuse and independent rational comparisons |

Keep the accepted proof sources, raw type pin, and existing challenge
statements. Tests may consume the compiled production drivers and
selections. Do not copy their numerical operators into the inventory.
No new theorem, axiom, error certificate, entropy claim, solver fork,
accepted mesh class or distribution qualification is introduced.

## Acceptance checks

- Reconcile the roadmap with the baseline and check that all accepted
  binding names in the matrix resolve to cataloged and audited declarations.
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
