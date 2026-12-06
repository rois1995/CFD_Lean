# KERNEL-UNIFY U2 · Periodic and fixed indexed 2D finite volume

**Decision requested.** Freeze the 2D contract, the legacy crosswalk and the replay baseline
`c376a0b3f3aefc415a21c23bd97d29cb7f965001` on `develop`. This is the merge of the
[independently reviewed U1 native integration](https://github.com/rois1995/CFD_Lean/pull/154#issuecomment-7449819209).
The [result map](KERNEL-UNIFY-U2-results.json) reserves the proposed claims.

## Principles compliance

- Apply [Principles §§3–6](../roadmap/PRINCIPLES.md#3-be-discretization-agnostic-at-the-right-level) and
  [Sequencing §§5–6](../roadmap/SEQUENCING.md#5-extensible-pde--physical-model-capability-architecture). Instantiate the U0 `Mesh`, `Space`
  and `Stencil` with Cartesian, sheared periodic and fixed indexed views. Distinct face incidences retain
  their own displacement even when they refer to the same neighbor. Fixed boundaries supply a tagged
  exterior state through `ExteriorTrace`.
- Apply [Principles §§7–10](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable).
  Reuse one component lift, signed scatter, cell-volume update and monadic tableau. Scalar gradient and
  limiting code receives geometry and a scalar field. The model supplies physical operations and the
  transfer consumes whole left and right states. Keep `RunState` as a mesh, its dependent space and its
  field. Time evolves the field on that space through `SemiDiscrete`. A fallible observer at each FE
  input can carry E1 audit state in its monad, including rejection before transfer and blend.
- Apply [Principles §§11, 16–18](../roadmap/PRINCIPLES.md#11-exact-real-floating-point-and-optimized-results-are-different-claims)
  and [Sequencing §10](../roadmap/SEQUENCING.md#10-variable-timestep--cfl-policy). Separate exact-real
  refinement, arithmetic-polymorphic equality and same-runner binary64 replay. Keep numerical operations
  behind selected capabilities. A single model registry at the case decode supplies the data decoder,
  transfer and speed capabilities, state validation and output encoding for the supported routes.
  The multidimensional CFL bound uses the shared cell-rate reduction defined below.

## Scope and claims

| ID | Required result |
| --- | --- |
| KU2-L | Instantiate the shared path on periodic Cartesian and sheared meshes and fixed indexed triangles and patches. Periodic scalar advection and Burgers support first order, unlimited and Barth–Jespersen MUSCL, and FE, SSPRK2 and SSPRK3. Reuse the scalar raw gradient and limiter. The supplied-factor path uses the same componentwise factor field at every FE evaluation and recomputes raw gradients on that stage state. Fixed fixtures retain first-order upwind and Euler Rusanov with their recorded exterior states. The shared cell-rate reduction serves both periodic drivers. |
| KU2-E | Prove equality through the shared lift, transfer, scatter, update and tableau for the legacy surfaces below under their original arithmetic, indexing and admissibility hypotheses. Retain the old operation and fold order and preserve exposed stage, transfer and CFL observations, including the cell-rate equality witnesses below. |
| KU2-R | Give a generic indexed-to-exact-real refinement with matching oriented areas, positive volumes, ordered incidences, component maps, reconstruction and transfer. Prove the singleton component equality and lift residual and mass correspondence through each FE/SSP readout, including supplied factors. Recover periodic conservation and fixed boundary amount balance and the accepted scalar and Euler corollaries at their original hypotheses. |
| KU2-D | Migrate both `fv2d` routes after their source-pin amendment. Compile the coupled rational control through the production path, run inherited controls and replay the frozen cases and the later-stage CFL stop with saved partial output. Preserve validity checks, time plans, emitted fields and scientific result bindings. |

The fixed fixture path uses its existing one-step interface. The periodic Burgers result excludes fresh
maximum-principle, monotonicity and contraction claims. Reconstructed periodic 2D Euler remains a later
milestone. The SU2 reader and physical boundary-condition implementation follow U2 under their own freeze.

## Legacy equality crosswalk

Expose the witnesses in the 2D compatibility layer as the legacy short name followed by `_eqGeneric`,
qualified by the legacy surface where names recur. Transport periodic cell slots through the existing
`N × N` row-major indexing and fixed cells through the decoded vector slots. The periodic mesh face slots
follow the accepted east/north enumeration. For fixed meshes retain interior faces before boundary faces
and the owner addition before the neighbor subtraction. Preserve the component order at every pack/read-back
and at exterior states.

| Surface | Required legacy entry points and bindings |
| --- | --- |
| Geometry and assembly | `Periodic.generate`, `generateSeam`, `PeriodicMUSCL.incidences` and the fixed indexed decoder. Relate node/point and face/area geometry, center and seam offsets, cell measure, face order, signed scatter and fixed boundary tags. Carry [fixed geometry](MD-fixed-geometry-results.json), [fixed assembly](MD-fixed-mesh-assembly-results.json) and [MD-MESH](MD-periodic-mesh-results.json). |
| Reconstruction | `PeriodicMUSCL.rawGradients`, `factors`, `traces` and `PeriodicBurgers.tracesWith`. Lift the same scalar reconstruction per component and retain the LR-A1 seam offsets and preprocessing. Supplied factors are indexed by cell and component and remain fixed across the tableau. Carry [LR](MD-linear-reconstruction-results.json), [LR-A1](MD-linear-reconstruction-amendment-1-results.json), [MD-MUSCL](MD-muscl-results.json) and [MD-MUSCL-X](MD-muscl-exec-results.json). |
| Periodic advection | `PeriodicMUSCL.transfers`, `residual`, `forwardEuler`, `blend`, `ssprk2`, `ssprk3` and `FV2Driver.physics`. Use the oriented velocity projection and accepted upwind tie. Preserve the geometry-based speed and planning. Carry [upwind](MD-scalar-advection-results.json), [indexed scalar](MD-scalar-array-results.json) and MD-MUSCL-X. |
| Periodic Burgers | `PeriodicBurgers.dissipation`, `flux`, `transfersFrom`, `transfersWith`, `scatterInterior`, `forwardEulerWith`, both supplied-step SSP compositions, `transfers`, `residual`, `forwardEuler`, `ssprk2`, `ssprk3` and `FV2Driver.burgersPhysics`. Relate `stageDissipations`, `localRates` and `speed` to the same oriented traces used by the transfer. Preserve stage-local validity failures, rate fold order, speed scaling and first-cell tie. Carry [MD-BURGERS-2D](MD-burgers-2d-results.json), including zero supplied factors over ℝ. |
| Fixed scalar and Euler fixtures | `Mesh2D.transfers`, `scatter`, `advance`, `step`, `upwind`, `Euler2D.physical` and `flux` and the indexed driver report. Use the existing exterior state at each boundary face. Compare both transfer arrays, signed boundary amount, and final means. Carry the fixed and [E2](MD-euler-fv2d-results.json) results. |

## Multidimensional CFL reduction

For each ordered face, compute one non-negative integrated rate from its oriented area and lifted
left/right pair. The default capability takes the maximum of the two diagonal `Model.speed` values
after validating both. A flux with its own integrated coefficient may provide that rate and its
validation, as periodic Burgers does. Traverse `Mesh.orderedFaces` and add the rate to both incident
cell slots through `CellIndex`, owner first. A tagged exterior face contributes only to its owner.
Two incidences of a self-face contribute twice to their one cell. Start with zero and complete face
validation before the cell pass. An invalid pair or rate reports the first offending face's owner.

Divide each sum by `two * volume` in cell-slot order and reject the first invalid cell measure
or resulting rate. Reduce from `(0, 0)` by strict increase, so positive ties retain the first cell
and zero rates return the initial slot. The result is a rate per unit time. The CFL policy uses
`dt * maximumRate`; a compatibility driver can expose its old speed by multiplying the maximum
by its characteristic length `q`. This reduction defines a rate used for planning and stage
observations. Each model retains its own stability hypotheses. U1's `faceSpeedMaximum` remains
a separate 1D rule and keeps its checked endpoint and owner-tie semantics.

- **Periodic Burgers.** Supply the exact `stageDissipations` coefficient
  `abs(area.x + area.y) * max(abs(left), abs(right))`. The two finite scans in the legacy
  driver validate the face pairs and their coefficients before the rates. Prove
  `PeriodicBurgers.localRates_eqGeneric` by equality of the ordered rate fold and
  `PeriodicBurgers.speed_eqGeneric` by equality of the cell scan and its final multiplication
  by `q`. The result includes the old first-cell tie and any non-finite result after scaling.
  The reduction over distinct neighbors uses the original owner/neighbor order and divides by
  `Scalar.two * volume`. Decoded legacy meshes already have finite positive volumes.
- **Periodic advection.** The rate uses `abs(v · area)`. On a periodic sheared mesh with
  spacing `q > 0`, each cell sees an east/west pair with rate `q * abs(ax - shear * ay)`
  and a north/south pair with rate `q * abs(ay)`. The normalized result is uniform and
  `q * maximumRate = abs(ax - shear * ay) + abs(ay)` over ℝ, including zero speed and the
  initial slot for ties. Prove that specialization as `PeriodicMUSCL.advectionRate_eqGeneric`.
  Preserve the driver’s preflight finite check and evaluate the final logical-speed expression
  in its original binary64 order through the constant-rate specialization of the shared reducer.
  A Float equality must compare this specialization to `FV2Driver.physics`; the real identity
  does not justify replacing the binary64 expression by summed physical-area rates.

## U0 compatibility review

The freeze covers the following 2D cases of the closed `ArithmeticProfile` and the explicitly
proposed advection extension. Select the profile inside the compatibility adapter and keep the
spatial and time paths shared. Canonical new instances use oriented rates and the shared cell-rate fold.

| Profile | Scope and arithmetic |
| --- | --- |
| `.periodicBurgers2D` | Already specified by U0. Retain the scalar sum divided by `two` before projecting the central flux in direction `(1,1)`, and divide the integrated dissipation by `two` before multiplying the state jump. Keep the existing incidence offsets and scale-before-dot trace. Use the shared signed scatter, cell-volume update, and the face/cell rate folds specified above, with the old `q` multiplication at the driver boundary. |
| `.fixedEuler2D` | Already specified by U0. Fixed first-order fixtures read cell means and oriented exterior states. Preserve legacy `FV1D.face` multiplication with half computed as `1 / 2` at the original arithmetic assumptions. Retain the generic scatter and update. This fixed one-step path has no adaptive CFL estimate. |
| `.periodicAdvection2D` | Proposed U0 amendment for the native CFL readout only. Compute the uniform logical-speed value in its historical order, validate it before planning, and return slot zero through the constant-rate specialization. This uses the shared maximum policy without numerically resumming projected binary64 face rates. The spatial transfer, scatter and update remain canonical. Fixed scalar fixtures need no additional profile. |

Any further profile or shared signature change needs its own independent amendment before use.
The active MD-BURGERS-2D hashes include `PeriodicMUSCL.lean`, `PeriodicMUSCLRefinement.lean` and
`FixedMesh.lean`; keep them unless an amendment clears the exact replacements. The U2 driver
amendment will identify the replacement revisions of `FV2Main.lean` and `FV2Burgers.lean`
against the historical driver evidence and fixed-fixture replays. The
[MD-BURGERS-2D freeze](../reviews/MD-BURGERS-2D/Contract_Freeze.md) records `FV2Main.lean` and
`CaseFile/Planar.lean` at its reviewed revision. Keep both accepted fixture and periodic replay
artifacts, the original contracts, and the approved Lean types and checker provenance.

## Fifth U0 paper check · SU2 mesh with physical boundary conditions

The first stress test after U1 and U2 reads an unstructured 2D/3D SU2 mesh and exercises non-periodic
physical boundaries at architecture levels 1, 2 and 6. The reader resolves point and element connectivity
to enumerated cells and faces and maps the mesh marker names to `BoundaryTag` values. It verifies
orientation, incidence, positive measures and a unique marker for each exterior face before making a
`Mesh`. Marker names are geometry data. Case semantics map the tags to conditions. [SU2 mesh format](https://su2code.github.io/docs_v7/Mesh-File/)

- **Mesh and space.** Split a unit square along its diagonal from `(0,0)` to `(1,1)`. The lower
  triangle owns the interior face with oriented area `(-1,1)`. Each volume is `1/2`. The two
  incidences refer to separate cell slots and the four outer edges carry boundary tags. The 3D analogue
  uses two tetrahedra sharing the unit right triangle in `z=0`, with fourth vertices at `z=1` and
  `z=-1`. Its face area vector is `(0,0,-1/2)` when owned by the upper tetrahedron, and each
  volume is `1/6`. The mesh adapters choose their point and area types. Both use `cellSpace` for one
  mean per cell, with the same dependent state and residual.
- **Exterior states.** For scalar velocity `(1,0)`, the square's west inflow provides a prescribed
  value `g(t)`. The east outflow returns the interior trace. The top and bottom have zero normal
  transfer. `ExteriorTrace` gets the current stage time, boundary face and tag, and the reconstructed
  interior state. For means `u_A` in the lower triangle and `u_B` in the upper, the diagonal
  transfer is `-u_B`. Its signed contributions cancel in the total residual. The west and east
  transfers give total residual `u_A - g(t)`, so one FE step changes total amount by
  `-dt * (u_A - g(t))`. The constant state `u_A = u_B = g(t)` has zero residual in both cells.
  The tetrahedral pair uses the same assembly with the 3D area vector and velocity projection.
- **Reconstruction near a boundary.** Use real cells in `Stencil.samples` and store physical
  center displacements and face offsets in `Stencil.geometry`. LR-A1's affine check uses full-rank
  one-sided samples, with an explicit first-order fallback when the two-cell example has insufficient
  rank. Barth–Jespersen limits the reconstructed owner trace with that stencil's real-cell extrema.
  The exterior state for the transfer is then formed at the evaluated boundary face. The later
  stress-test freeze must state the stencil and fallback. If it requires boundary samples carrying
  prescribed values inside a coupled variable map, examine the stage-local sample representation
  before implementation.
- **Operator and time.** Build `fvResidual` with the ordered face pairs and tagged exterior
  realization. Compose the resulting residual and volume mass with `SemiDiscrete`, then use
  `runTableau` on one mesh/space pair. The shared cell-rate reduction reads the same oriented area
  and boundary/interior pairs. In the square example, both cells see integrated absolute rates
  summing to two, so each rate divided by twice its volume is two. In 3D only the area projection
  changes. This fits the frozen interface for the specified one-sided
  reconstruction and supplied exterior states. Any interface change discovered by the paper review
  must be frozen as a U0 amendment before the affected code lands.

## Replay gates

- Feed the [reviewed rational oracle](https://github.com/rois1995/CFD_Lean/blob/4c9db75e57d98ff5c30e8a503b69e2d261f84781/benchmarks/ReviewCases/md_unify_2d_oracle.py)
  to the production ℚ path at Cartesian and sheared `N = 2`. Check two independent component factors,
  a coupled transfer, exact face pairs, residuals, amount balance and each FE/SSP stage. Compare zero
  factors, freshly recomputed factors, and a distinct supplied field that remains fixed at every stage.
  Keep inherited scalar, dissipation and CFL tests, including coincident neighbor labels with distinct
  incidences and a later-stage CFL rejection.
- Build the frozen baseline and candidate separately on the same runner. Compare exit status and every
  console and saved byte using identical arguments, paths, snapshot cadence and `CFDLEAN_REVISION`.
  Preserve the digest, both source revisions and exact invocations in the replay report. The following
  inventory is relative to `cases/` at the frozen revision. Use the committed defaults except for
  `burgers2d-shock-sheared-bj.json`, with `--cells 16` on both binaries as in the passing U1 replay.
  Keep the original larger shock run in its study workflow.

| Family | Case files |
| --- | --- |
| Advection | `advection2d-sine-cosine.json`, `advection2d-sine-cosine-fe.json`, `advection2d-sine-cosine-muscl.json`, `advection2d-sine-cosine-bj.json`, `advection2d-sine-cosine-sheared.json`, `advection2d-sine-cosine-sheared-fe.json`, `advection2d-sine-cosine-sheared-muscl.json`, `advection2d-sine-cosine-sheared-bj.json` |
| Burgers | `burgers2d-sine.json`, `burgers2d-sine-muscl.json`, `burgers2d-sine-bj.json`, `burgers2d-sine-sheared.json`, `burgers2d-sine-sheared-muscl.json`, `burgers2d-sine-sheared-bj.json`, `burgers2d-shock-sheared-bj.json` |
| Fixed indexed | `fixed-scalar-patch.json`, `fixed-scalar-triangles.json`, `fixed-euler-patch.json`, `fixed-euler-triangles.json` |
| Failure | The synthesized three-by-three SSPRK3 Burgers stage-stop case in [the U1 replay](../scripts/replay_u1_native.py), expecting status 2 and identical partial output. |
