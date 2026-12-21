# F9 periodic affine decoder source transition

The F9 scientific proposal is frozen at `f271122ae9506fe69ee49ac2a81943f84a1570d7`.
The only live source affected is `CaseFile/Planar.lean` from develop
`613ff99af464d836fc80233e1d79e3c9beba3ca9`.

| Object | SHA-256 |
| --- | --- |
| Source predecessor | `759913581b5d3b71d5a38e9b8f743a2b601c3cde8bed5f8bc34fbd69809b1058` |
| Exact preview | `17608eb5d23212bff1297585844c40b03c8f2fd5eda66b9ecadb1458e4b07869` |
| Source successor | `694877fdb5d651801eba85e2cbbe48f943603135a45589273ce28ec0704a54ea` |

The existing planar case decoder owns the model, geometry, constants,
initial and exact data, reconstruction and legacy validation. Extend it
with a capability used only by the explicit F9 periodic Euler dispatch.
The old `decode2` and `decode` call the same body with the capability
false. Non-Euler routes retain existing restrictions even when the new
capability is passed. The extension waives the legacy blanket zero-shear
test on Euler, covering first order, unlimited MUSCL, directional MUSCL,
explicit geometric Barth–Jespersen and WENO. The F9 route is accountable
for the exact affine geometry, verified reconstruction moments, face rates
and entropy checks. The historical implicit-uniform alias of
Barth–Jespersen remains in its old route. The new stage profile plus the
explicit `barth-jespersen` limiter selects the geometric factor and reports
its actual witnesses.

F9 validates `flux` before building the legacy input view.
Explicit Rusanov is allowed. Other fluxes are refused in F9. The F9
raw invariant-domain check is admitted on MUSCL and WENO with the required
geometry and sample admissibility, including an applicable affine chart.
The legacy zero-shear invariant-domain check remains in the historical
decoder when invoked in the legacy route. F9 validates
`invariant_domain.mode=check` and maps it to its explicit raw check.
It refuses `scale` for Euler, conflicting correction selections and a
first-order correction. The selected case controls, actual time plan
and original case bytes are retained for execution and replay.

## Cases and consumers

Use the F9 joint matrix for the applicable combinations of model,
reconstruction, limiter, shear, invariant-domain and flux. Old routes
preserve every prior accepted or refused combination. The explicit F9
profile refuses scalar models, fluxes outside Rusanov, and conflicting
selectors. For Euler on zero or nonzero finite shear with valid chart,
first order admits no limiter or independent correction. MUSCL admits
none, each established directional limiter and explicit geometric
Barth–Jespersen. WENO admits its epsilon and no MUSCL limiter. High-order
Euler admits the raw check or exactly one of the F9 corrections under
the frozen prerequisites. Every other combination is refused with its
actual unmet prerequisite. Invalid or degenerate geometry is refused.
The first-order, unlimited MUSCL, directional MUSCL, geometric
Barth–Jespersen and WENO positive controls on the sheared Euler path
are required, alongside zero-shear controls and malformed options.

Direct consumers are FV2Main, CaseCheckMain, EulerFace/Driver,
MD64BurgersReplay, MD64EulerCartesianReplay,
benchmarks/FV2DDriverStageReplay.lean (through Planar.decode), and the
explicit F9 PeriodicRun reader. The F9 baseline inventory reads source anchors in
Planar. Historical source readers include F7 retained, BLK-HLLX, BLK-HO
and U2 decoder bindings in scripts/verify.py. Regenerate the live
SHA256SUMS entry with CI. The composability matrix refusals for sheared Euler, Euler explicit
flux and invariant-domain on sheared geometry remain valid on the
ordinary route. Run benchmarks/ReviewCases/finite_volume_composability.py
(including sheared-euler, euler-explicit-flux and domain-geometry),
the test_case_file sheared directional MUSCL and WENO refusals,
benchmarks/FV2DDriverStageReplay.lean in Lean verification and
c3-periodic-stage-archive, and the BLK-HO and BLK-HLLX replay workflows
triggered by CaseFile changes.

The legacy equality fixture is generated in an isolated Lean source from
the exact successor module and the exact archived decode2 body. A
definition with the archived body and a proof of equality are appended
inside the same toplevel module, so its private helpers remain in scope.
The test checks the archived and successor identities first and Lean
checks the theorem. Neither production source contains a second decoder.

Bind exact successor and predecessor Git blobs, SHA-256 and ancestry
before projecting the historical bytes to the F7, U2, MD64 and prior
reader checks. Recompute new active sources in the generated metadata.
Do not update any archived pin value.

Predecessor Git blob `881bf34268f75b40aeb1b640823bb4e17af5e5e4`.
Successor Git blob `2a5a5324de076b044f59ce69cfc062df1f02e75f`.
