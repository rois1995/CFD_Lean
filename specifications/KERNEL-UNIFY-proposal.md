# KERNEL-UNIFY U0 · Layered numerical kernel

**Decision requested.** Independently freeze this architecture and its [result map](KERNEL-UNIFY-results.json)
against the PR head after Integration CI passes. The source inventory is based on
[`develop` at `d83304f2c86598f68da839b4a7f364038d33a14d`](https://github.com/rois1995/CFD_Lean/tree/d83304f2c86598f68da839b4a7f364038d33a14d).
U0 authorizes a design review. U1–U4 each require a scoped proposal, independent freeze, implementation and
independent acceptance, with CI evidence at the reviewed revision. The earlier [MD-UNIFY-2D draft](https://github.com/rois1995/CFD_Lean/pull/147)
supplies U2's periodic compatibility and replay requirements. Periodic reconstructed MD-EULER-2D stays paused until U2 is accepted.

## Principles compliance

| Existing principle | Design rule and how the implementation got here |
| --- | --- |
| [§3 Discretization independence](../roadmap/PRINCIPLES.md#3-be-discretization-agnostic-at-the-right-level) | Specialize reconstruction by method and geometry. Within cell-centered FV, scalar reconstruction sees geometry and scalar data, and a common lift handles every model. Periodic advection originally packaged reconstruction with its flux to deliver MD-MUSCL. Burgers could reuse the gradients but still repeated transfer and update wiring. |
| [§4 Mesh and field](../roadmap/PRINCIPLES.md#4-keep-mesh-and-field-conceptually-distinct) | Pass a runtime mesh and discrete space, then a field indexed by that pair. The existing `Fin n` and `Fin (N*N)` index sets certified concrete periodic and fixed fixtures. They remain representations inside individual mesh/space values. |
| [§6 Boundary layers](../roadmap/PRINCIPLES.md#6-physical-boundary-conditions-and-discrete-boundary-realizations-are-different-layers) | Seam pairs are interior incidences. Existing fixed-fixture exterior values are inputs to the FV boundary realization. Physical boundary semantics, including future weak terms, sit above the realization. |
| [§9 Geometry-aware reconstruction](../roadmap/PRINCIPLES.md#9-reconstruction-and-gradients-are-geometry-aware-components) | Width-aware 1D differences and LR-A1 seam geometry supply the stencil and evaluation data. Uniform 1D differences have their own legacy arithmetic expression. Euler minmod and other limiters accumulated separate width/stencil code while retaining the accepted reconstruction routes. Share those expressions through scalar operators. |
| [§10 Time](../roadmap/PRINCIPLES.md#10-time-evolution-is-more-general-than-one-fixed-explicit-step) | `Time.SSP` already gives the mathematical composition. Earlier executable milestones added blends beside each independently refined FE route. Share the tableau and stage order, and keep planning and observation above it. |
| [§16 Concrete milestones](../roadmap/PRINCIPLES.md#16-stress-test-abstractions-with-concrete-milestones) | Exercise the interfaces on the existing mesh/model combinations and new 1D advection. The four paper checks below constrain the design. Implementation scope is explicit cell-centered FV. |
| [§17 Model capabilities](../roadmap/PRINCIPLES.md#17-new-equation-systems-enter-through-capabilities-not-solver-clones) | Generalize the existing `FV1D.Model` capability boundary. FV1D-U unified selection around accepted executable kernels first. That made options orthogonal at the API but left the Burgers branches and the Euler lift and time composition in place. |
| [§2](../roadmap/PRINCIPLES.md#2-separate-pde-semantics-discretization-execution-and-machine-arithmetic), [§7](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable), [§8](../roadmap/PRINCIPLES.md#8-conservation-and-admissibility-are-first-class-global-invariants), [§11](../roadmap/PRINCIPLES.md#11-exact-real-floating-point-and-optimized-results-are-different-claims), [§13–14](../roadmap/PRINCIPLES.md#13-parallelism-and-repartitioning-live-below-numerical-semantics), [§18](../roadmap/PRINCIPLES.md#18-arithmetic-precision-belongs-to-the-execution-backend) | Separate layer laws, exact-real refinement, operation-order equality and backend certificates. Preserve the provenance of each run and the accepted hypotheses of each certificate. |

The [geometry and execution spines](../roadmap/SEQUENCING.md#summary-dependency-spine) still govern prerequisites.
[§4](../roadmap/SEQUENCING.md#4-general-fixed-control-volume-geometry) supplies explicit measures and incidence,
[§5](../roadmap/SEQUENCING.md#5-extensible-pde--physical-model-capability-architecture) supplies capability boundaries,
and [§8](../roadmap/SEQUENCING.md#8-geometry-aware-multidimensional-gradients-and-reconstruction) motivates reuse
from already exercised gradients. [§10](../roadmap/SEQUENCING.md#10-variable-timestep--cfl-policy),
[§11](../roadmap/SEQUENCING.md#11-implicit--steady--nonlinear--linear-solver-architecture) and
[§12](../roadmap/SEQUENCING.md#12-residual-semantics-and-stopping-criteria) put timestep selection, solvers and stopping
criteria above an operator with explicit residual semantics. [§17](../roadmap/SEQUENCING.md#17-mesh-dependent-state-model)
allows fixed indexed views within a runtime context. [§18](../roadmap/SEQUENCING.md#18-ale--moving-meshes) will add
mesh motion and the geometric conservation law, [§19](../roadmap/SEQUENCING.md#19-conservative-mesh-to-mesh-remapping)
supplies certified field transfer, and [§20](../roadmap/SEQUENCING.md#20-refinement--coarsening--amr) puts refinement
and coarsening after those interfaces. Fixed geometry with a dependent field needs only the context for the current
step. U4 will record the exercised interfaces in these sections and both spines, and clarify specialization by
method/mesh in Principles §§3, 9 and the instance extension rule in §17.

## Inventory on develop

| Surface | Shipped code and duplication |
| --- | --- |
| 1D Burgers | [FV1DUnifiedSSP](../CFDLean/Exec/FV1DUnifiedSSP.lean) has 15 dispatch arms. Uniform and graded first order and MUSCL each supply FE, SSPRK2 and SSPRK3. WENO shares one width-based route across both mesh selectors. [Kernel](../CFDLean/Exec/Kernel.lean), [LimiterKernel](../CFDLean/Exec/LimiterKernel.lean), [NonuniformKernel](../CFDLean/Exec/NonuniformKernel.lean), [ReconstructedKernel](../CFDLean/Exec/ReconstructedKernel.lean) and [UnifiedMUSCL](../CFDLean/Exec/UnifiedMUSCL.lean) hold the individual kernels. FV1D-U connects them via dispatch and refinement theorems. |
| 1D Euler | First order uses [FV1D.Model](../CFDLean/Exec/FV1D.lean) and its uniform/graded updates. [EulerReconstruction](../CFDLean/Exec/EulerReconstruction.lean) has the minmod width expression and WENO via `wenoCell`, then explicit reconstruction of three columns. `UnifiedMUSCL` separately builds three columns for other limiters and already proves a minmod correspondence. Both feed `reconstructedStep` with paired fallback. `eulerBlend`, `eulerSsprk2Step` and `eulerSsprk3Step` repeat the scalar SSP structure. [FV1DDriverStages](../FV1DDriverStages.lean) also spells out composition to observe intermediate states before the driver dispatches the full step. |
| 1D advection | [ScalarAdvection](../CFDLean/Schemes/ScalarAdvection.lean) and `ScalarMUSCL` provide mathematics. `fv1d` only dispatches Burgers and Euler. The executable advection instance is new. |
| Periodic 2D | [PeriodicMUSCL](../CFDLean/Exec/PeriodicMUSCL.lean) couples advection upwind to LR-A1 gradients, Barth–Jespersen factors, traces, transfers, scatter and SSP. [PeriodicBurgers](../CFDLean/Exec/PeriodicBurgers.lean) reuses the gradient/trace helpers, repeats explicit-factor trace assembly and transfer/FE wiring, and exposes `ssprk2With` and `ssprk3With`. Its Rusanov dissipation also feeds the stage CFL rate calculation. |
| Indexed 2D fixtures | [FixedMesh](../CFDLean/Exec/FixedMesh.lean) already shares transfer, scatter and update for upwind scalar and first-order Euler on triangles and patch, including prescribed exterior states. [Euler2D](../CFDLean/Exec/Euler2D.lean) already adapts `FV1D.face` to an oriented area using a four-component state. Periodic Euler has no accepted executable branch. |

Reuse `limiterSlope`, `wenoCell`, the geometry and scalar reconstruction correspondences, `FV1D.Model`,
fixed-mesh scatter, and the existing SSP combinators and theorems where their signatures fit.
The inventory includes [both 2D adapters](../FV2Main.lean) and [Burgers CFL observation](../FV2Burgers.lean).

## Six FV layers and their contracts

The signatures below describe data flow. U1 introduces the pieces needed by 1D, and U2 tests the same interfaces in
2D. Let `m` be a runtime mesh, `s` its cell-mean space, `I = Dof(m,s)`, and `Field S = I → S`.
Finite arrays and vectors refine this indexed view. Let `Area` be the mesh's oriented area representation.

1. **Scalar limiters.** Use `Limiter → α → α → α` for the two 1D differences. Factor the 2D
   Barth–Jespersen calculation into a scalar bound/candidate from the mean, local range and trial increment, with the
   incidence reduction supplied by reconstruction. Neither function consumes a model, dimension or mesh.
2. **Scalar reconstruction.** Given the mesh stencil, scalar field and reconstruction parameters, return the raw
   scalar trace at each ordered cell incidence. First order reads the mean. MUSCL selects width-aware 1D
   differences or the LR-A1 gradient with offsets and optional Barth–Jespersen factors in 2D. WENO-JS5 in 1D reuses
   the reflected `wenoCell` stencil and epsilon. Periodic 2D also accepts supplied factors. Preserve distinct
   incidence slots even when two slots refer to the same neighbor at `N = 2`.
3. **State lift and admissibility.** Represent the current states by `Fin d → α`, with scalar pack/read-back
   at `d = 1`. Reconstruct each component once per stage and assemble the state before evaluating flux.
   The current variable map is identity on conserved variables. A future model map may supply a forward and inverse
   transform plus its stencil context. The same transform must be used consistently for a cell's reconstruction,
   and admissibility is decided after the inverse map. The model supplies the admissibility predicate, its executable test and its soundness
   obligations. If either Euler 1D trace fails, return both means, preserving the existing check order and requiring
   admissibility of the mean for the selected-pair theorem. The 2D interface selects over the whole cell's set of
   traces, so a future Euler rule can reject all of them together. Scalar instances use the identity selection.
4. **Transfer.** Extend `FV1D.Model`'s add/subtract/scale, physical flux and pair speed with an oriented area
   argument and state zero. A unit, positively oriented area recovers the 1D record. Return one area-integrated
   numerical transfer from the full left/right states, using Rusanov or the accepted advection upwind alternative.
   Rusanov subtracts half the integrated speed times the state jump from the central convective term. A mesh supplies
   orientation. The model supplies the projected physical flux and integrated pair speed, with orientation and
   consistency laws stated explicitly on the real reference. All operations remain over `Scalar α`, with
   `ScalarSign α`, comparisons and square root only where required. The same trace pair and dissipation feed the
   Burgers CFL observer. Future flux alternatives plug into this layer.
5. **Residual and scatter.** Iterate the mesh's ordered faces, obtain one transfer per face, then accumulate each
   interior transfer with opposite signs at owner and neighbor and each boundary transfer with its outward sign.
   The mesh view supplies incidences, measures, stencil data and boundary tags. Boundary realization gets the
   interior trace and prescribed exterior data. Return integrated residual `R : Field S → Field S`. Division by
   volume belongs to the FV inverse mass. Use the existing periodic gather difference in 1D and ordered fixed-mesh
   scatter in 2D as implementations of the signed incidence reduction. The algorithm consumes the same contract in
   each dimension and sees no coordinate count.
6. **Time.** Expose `R` and inverse mass to form the FE step, and feed the step to common Shu–Osher FE,
   SSPRK2 and SSPRK3 combinators over a fixed context. SSPRK2 blends `half*u + half*E(E(u))`. SSPRK3 forms
   `w = threeQuarters*u + quarter*E(E(u))` and returns `third*u + twoThirds*E(w)`. Every FE call reconstructs from
   its input. Stage observation shares this schedule, including early abort, and sees the same stages and output
   arrays as the legacy driver and certificate consumers. Adaptive/fixed timestep policy, clocks, CFL validation,
   diagnostics and I/O consume the operator and stage observations from above. Given supplied 2D factors, reuse that
   same input field at every FE stage.

### Arithmetic and proof boundary

Equality under abstract executable operations requires the accepted evaluation expressions. Factor their
differences at the operation that differs. Uniform Burgers first order and MUSCL use
`u + dt * (-(out - in) / dx)`. The other 1D routes and fixed 2D use `u - scale(dt / volume, R)`.
The 1D gather retains `out - in` without a leading zero. The 2D scatter retains its initial zero and face order.
Uniform Burgers MUSCL uses unscaled differences. Explicit widths, even equal widths, keep width scaling where
the existing route uses it, including uniform Euler MUSCL. Scalar Burgers first order on a uniform mesh and scalar
Burgers MUSCL divide by two in their Rusanov expression. The generic FV1D face uses multiplication by a supplied
half, with its current operand order. Periodic Burgers applies area projection after averaging the physical fluxes
and divides integrated dissipation by two. Upwind retains its signed branch including the zero tie. Use shared
transfer algebra with the required averaging/projection expressions, and shared FE with the required cell update
expression. These are compatibility inputs at the flux, reduction or arithmetic layers. Model/reconstruction/mesh
selection constructs these inputs once and never selects a separate face loop or time loop.

Prove signed cancellation and boundary amount balance once over exact-real scatter with valid incidence and
positive volumes. Prove constant preservation given constant traces, consistent flux, compatible exterior
states and geometric closure. Prove relabeling with an incidence/geometry-preserving equivalence on the real
reference. An executable relabeling theorem additionally requires preserved arithmetic order or justified
commutativity. Prove indexed refinement once, assuming reconstruction, flux, geometry, state operations and
update correspond to their mathematical counterparts. Reuse `Time.SSP` for conservation, fixed points and convex
invariants whenever the underlying FE hypotheses hold. Model results keep their original conditions, including
scalar maximum bounds, TVD and L¹ contraction and Euler admissibility/fallback. A successful trace fallback gives
admissible traces from admissible means. Positivity of an update still needs its own flux/CFL hypotheses.

## Library architecture and paper checks

| Level | Interface and responsibility |
| --- | --- |
| 1. Mesh and topology | Runtime mesh values with cells, faces, edges and nodes, connectivity, geometry, orientation, boundary tags and validity data. 1D/2D/3D and unstructured cases provide these interfaces. |
| 2. Discrete space and field | `space : Space mesh` describes DoFs and local-to-global restrictions. A run state is `Σ mesh, Σ space : Space mesh, Dof mesh space → U`. Cell/dual means, nodal spaces and cell polynomials choose their own layouts. Per-entity degree and hanging-node constraints or subface incidences belong in the layout/connectivity. Kernels may still use fixed indexed views of the current pair. |
| 3. Physical capabilities | Extend the existing model with the capabilities used by the method, such as convective and viscous flux, sources, entropy, eigenstructure, variable maps and admissibility. EOS is a separate constitutive input. A solver needing further constraints can consume other capabilities. |
| 4. Semi-discrete operator | At each mesh/space, assemble integrated `R(t,u)` from local volume and face contributions with quadrature, and provide the mass action or solve needed for `du/dt = −M⁻¹R(t,u)`. FV uses diagonal volume mass and the six-layer implementation above. DG and FEM can use different test functions, local assembly and mass solves behind this boundary. |
| 5. Shared components | Numerical fluxes for FV and DG, Green–Gauss and least-squares gradients, quadrature and limiters. Each depends on just the needed geometry, space or model capabilities. |
| 6. Boundary conditions | Physical data and semantics feed a method-specific discrete realization, such as exterior states, dual transfers or weak boundary terms. |
| 7. Time and solvers | Explicit RK consumes an operator and mass action or an induced step on one space. Later implicit, pseudo-time and steady methods consume residuals, Jacobian actions, linear and nonlinear solves and stopping criteria through this boundary. |
| 8. Execution and provenance | `Scalar` arithmetic backends, serial/parallel refinements, output and provenance. Allocation, partitioning and reduction schedules stay below the operator semantics. |
| 9. Certificates | Generic layer properties, instance hypotheses and specialized results, and backend-specific E1 bridges. |
| 10. Adaptation | Indicators read the operator and model above level 4, with later access to adjoints. Marking chooses changes to connectivity, local degree or geometry for h, p, hp or r adaptation. First-class transfer relates two mesh/space pairs and carries conservation/admissibility certificates as applicable. FV/DG can use conservative remap, and FEM projection or interpolation. Transfer at an adaptation event and restart time stepping in the new context. An SSP stage never mixes spaces. |

- **M1–M5 median-dual Euler.** The primal mesh retains its nodes and cells. The nodal space associates one
  conservative state with each vertex's median-dual volume. Its local kernels assemble dual interface and
  boundary-patch transfers into the nodal residual, with dual volume mass and the existing conservation bookkeeping.
  It consumes Euler physical capabilities and the common time interface without adopting the primal cell stencil.
  See the accepted [M5 conservation contract](M5.md) and [result map](M5-results.json).
- **DG p = 0.** Give each cell one constant test/trial basis function equal to one, with matching boundaries,
  face quadrature integrating the same transfer, and the same oriented numerical flux. The volume flux term
  vanishes because the test gradient is zero, the mass entry is the volume and the face residual is the signed
  FV first-order transfer. Under these premises, equality of the residual and mass action implies equality at
  FE and every SSP stage. A future DG milestone can state and prove this equality.
- **Continuous P1 FEM scalar advection.** The layout shares nodal DoFs across conforming elements and can apply
  constraints at hanging nodes. Element quadrature assembles the weak advection residual against each P1 basis
  function, with boundary terms for the chosen weak realization. The mass entries are integrals of products of
  basis functions and the time layer calls the mass solve on the assembled residual. The level 4 interface
  accommodates this non-diagonal mass and volume contribution.
- **One periodic 2D h-refinement.** Split each marked cell into conforming children, with subface incidences along
  coarse/fine faces and corresponding periodic seam subfaces. For a conservative piecewise-constant transfer
  copy the old mean to each child and keep untouched means. Positive child measures sum to the parent's measure,
  so the componentwise sum of volume times mean is preserved, and copied admissible means remain admissible.
  Rebuild seam, incidence and stencil geometry, obtain a new space/field pair, recompute the timestep limit and
  restart on that pair. A future adaptive FV proposal supplies its own reconstruction and CFL laws.

## Instances, equality witnesses and inherited claims

| Stage | Instance coverage |
| --- | --- |
| U1 | Periodic 1D implicit uniform and explicit-width meshes, including explicit equal widths. Burgers and Euler with first order, accepted MUSCL limiter family and WENO-JS5, with FE/SSPRK2/SSPRK3. Add constant-velocity scalar advection using the same options and a case-file route; scope its new scientific claims and controls in U1. |
| U2 | Periodic Cartesian and sheared 2D with upwind advection or Rusanov Burgers. Cover first order, unlimited and Barth–Jespersen MUSCL, FE/SSPRK2/SSPRK3 and the supplied-factor view. Fixed 2D triangles and patch use the existing first-order upwind and Euler Rusanov fixture paths, including their prescribed exterior states. |

For each row below, U1/U2 freeze a named crosswalk of every legacy entry point to its instance arguments, index and
state maps, equality declaration and inherited result IDs. The source modules and result maps below define the
minimum inventory for that crosswalk, including declarations imported by the drivers, studies, and E1 checkers.
Prove pointwise equality of the observations and array/vector equality of the exposed results under the original
arithmetic and input hypotheses, before specializing to ℝ. Where a mathematical claim has a wider domain than
its executable realization, retain its full statement and show the connection on the common domain.
Keep legacy names, signatures, elaborated types, verifier bindings and trusted challenge inputs. Carry accepted
proofs through the equality witnesses or derive the same statements as corollaries of generic laws and instance
lemmas. Keep pinned implementations as reference witnesses until amendments authorize the change. Route live
callers through the generic instance as each implementation lands. When pins permit, use compatibility definitions
or aliases for the old names, including any needed packing or indexing.

| Legacy proof and execution surfaces | Equality and transfer plan |
| --- | --- |
| Burgers B*/E0* and FVN/FVNA | Cover `rusanov`, periodic and explicit-width first-order and limiter slopes/traces/fluxes, original FE and SSP arrays and their iterations. Use the layer equalities for [Burgers accepted statements](Burgers-B0-results.json) through B1/B2/B3/B3b/B4 and E0/E0b/E0c, and [FVN](FV1D-nonuniform-results.json) and [FVNA](FV1D-nonuniform-array-results.json). Keep model-specific stability, TVD, contraction and restart hypotheses, weighted amounts and uniform reductions. |
| FV1D, FVA, FVP, FVT, WENO and FV1D-U | Bridge `FV1D.face`, `stepArray`, `nonuniformStepArray` and `reconstructedStep` with their admitted callbacks; `wenoCell`, `burgersWenoStep` and both WENO SSP updates; FVT's `EulerTraces.faceStates` and paired selection; `eulerComponent`, `eulerCell`, `eulerMusclCell` and `eulerMusclStep`; all Burgers/Euler selectors, blends, stage observations and CFL inputs. Cover [FV1D](FV1D-results.json), [FVA](FV1D-array-results.json), [FVP](FV1D-positivity-results.json), [FVT](FV1D-euler-traces-results.json), [WENO](FV1D-WENO-reconstruction-results.json) and [FV1D-U](FV1D-unified-results.json), including the amended width alignment. |
| Fixed mesh, LR, MD and E2 | Bridge fixed geometry, indexing, gradient and seam helpers, fixed transfers/scatter/step and Euler2D flux and fixture step, and the periodic raw gradients, factors, traces, dissipation, transfers, residual, FE and both SSP schemes. Include Burgers supplied factors, their zero-factor reduction over ℝ, stage dissipation pairs, rate aggregation and tie-breaking. Use [fixed geometry](MD-fixed-geometry-results.json), [assembly](MD-fixed-mesh-assembly-results.json), [LR](MD-linear-reconstruction-results.json), [LR-A1](MD-linear-reconstruction-amendment-1-results.json), [MD-MESH](MD-periodic-mesh-results.json), [upwind](MD-scalar-advection-results.json), [indexed scalar](MD-scalar-array-results.json), [MD-MUSCL](MD-muscl-results.json), [MD-MUSCL-X](MD-muscl-exec-results.json), [MD-BURGERS-2D](MD-burgers-2d-results.json) and [E2](MD-euler-fv2d-results.json). Use the same generic real refinement for all matching instances, with instance transfer and reconstruction premises. |
| E1 and its successors | Transport accepted statements and certificates through the equality of the precise legacy operations and stages they use. For audited/checked executions prove the existing trace/pack/enclosure correspondence on the accepted domain, including rejection and the admissibility premise where required. Exact-real equality alone cannot move a binary64 or interval pin. |

U2 retains the earlier draft's requirements for singleton equality, generic exact-real indexed refinement
(including supplied factors), SSP reading theorems and specialized corollaries. Reuse its rational oracle at
[`4c9db75`](https://github.com/rois1995/CFD_Lean/blob/4c9db75e57d98ff5c30e8a503b69e2d261f84781/benchmarks/ReviewCases/md_unify_2d_oracle.py)
and its coupled two-component control with Cartesian and sheared `N = 2` grids. Feed those exact predictions to
the production ℚ instance in U2, including separate factors per component, coupled transfer, zero/fresh/stale
factor controls, amount balance, and the legacy scalar and CFL controls. This tests that full states reach the
transfer and that coincident neighbor labels retain their distinct seam incidences.

## U3 pin amendments

Each amendment names the exact inherited revision and source hashes, the replacement revision and dependency hashes,
the equality witnesses (including each required stage output), and the unchanged declaration types, bounds, inputs
and exclusions. Regenerate active verifier evidence and manifests on the amended head. Retain the original
contract, raw-type pins, archived evidence and verdict. Independently freeze and accept each amendment, including
compiled replays and negative controls for its existing certificate. Keep protected files in use as required by
their pins until the applicable amendment clears them.

| Amendment | Pin inventory and required bridge |
| --- | --- |
| E1 baseline | [One-step results](E1-results.json) and [acceptance](../reviews/E1/Acceptance.md), plus the separately scoped [trajectory experiment](E1-trajectory-experiment-results.json). Preserve the historical experiment checkpoint. Bridge the accepted uniform Burgers FE and its operation-level native comparison. |
| E1P | [Results](E1P-results.json). Uniform first-order Burgers FE, each accepted step word, exact reference and accumulated weighted L¹ propagation. Include the verifier's inherited revision/source checks. |
| E1S | [Results](E1S-results.json). Reuse E1P FE correspondence and bridge the five SSPRK3 stage/combination outputs and checker/structured evidence with one frozen timestep. |
| E1M | [Results](E1M-results.json). Replace kernel and inherited E1 source pins via equality of the existing uniform limiter, traces, flux and FE arithmetic on its accepted scope. |
| E1I-B | [Results](E1I-B-results.json). Re-pin first-order Burgers FE/SSPRK3 with a bridge for decoded words and audited/interval stages. Keep the comparison/decoder contract and failure behavior. |
| E1I-M | [Results](E1I-M-results.json). Bridge uniform limiter FE/SSPRK3 and stage enclosures, and verify pinned case generator, driver and oracle dependencies against the same case-only evidence boundary. |
| E1E | [Results](E1E-results.json). Bridge first-order uniform Euler Rusanov FE/SSPRK3, including speed and square root, state packing and the public enclosure admissibility premise. Verify driver, interval, toolchain and oracle pins at the original domain. |
| E1W-B | [Results](E1W-B-results.json). Bridge uniform first-order Burgers FE and SSPRK3, including five stage outputs, weighted budget and gate fixtures. Verify the pinned dependency set and compiled checker. The Euler characteristic-basis work on develop is a [study](../references/E1W-E-study.md) with its own archived replay, outside the accepted certificate amendments. |

## Stages and acceptance gates

| Stage | Proposed gate |
| --- | --- |
| U0 · Architecture | Review the map, paper checks, arithmetic expressions, crosswalk requirements and staging at the exact proposal head. Freeze only after CI and independent review confirm the architecture can support all listed instances and pins. |
| U1 · 1D | Implement the six layers exercised by the 1D instances, their equalities and generic/model proof routes. Migrate `fv1d` dispatch and its stage observations. Compare baseline and candidate binaries on every committed runnable 1D case from the frozen baseline, including benchmark cases, covering all supported legacy mesh/reconstruction/time routes and failure controls from the existing regression suite. Exercise the new advection case through the driver with an independent exact reference. |
| U2 · 2D | Extend those layers to the periodic and fixed indexed meshes and migrate both `fv2d` routes. Run inherited controls and the coupled ℚ control above. Extend the [native replay](../scripts/replay_fv2d_continuity.py) to compare eight advection, seven Burgers and four indexed fixture cases at this baseline, plus the later-stage Burgers CFL stop including partial output. Freeze the complete case list against U2's implementation baseline. |
| U3 · Certificates | One independently reviewed re-pin amendment per E1 milestone above, after its kernel equalities exist. |
| U4 · Cleanup | Remove superseded bodies after checking imports, native call sites, bridges, trust pins and verifier references. Preserve compatibility names as thin definitions wherever required by accepted statement types. Update [ARCHITECTURE](../ARCHITECTURE.md), [AGENTS](../AGENTS.md), [CONCEPTS](../docs/CONCEPTS.md), Principles and Sequencing to document adding an instance instead of a copy. |

For the U1/U2 byte gates, build the frozen baseline and implementation candidate separately with the same pinned
toolchain and runner. Use the same case content, paths, flags, working/output paths and deterministic provenance
inputs including `CFDLEAN_REVISION`. Compare exit status, stdout, stderr, output file sets and every saved byte,
including manifests, mesh, snapshots, diagnostics and references. Use committed defaults and `--dump` and
`--snapshot-every 1` on the applicable 2D routes. Use the accepted case and driver regressions for applicable
negative and legacy fixture invocations. Archive the hosted run ID, command matrix, executable digests and both
revision SHAs. Native replay is additional evidence to executable equivalence and exact-real refinement.

Later milestones cover new fluxes beyond existing Rusanov/upwind, primitive or characteristic limiting, 3D,
non-periodic BC development beyond the fixed fixture inputs, periodic reconstructed Euler, DG/FEM, viscous or
implicit solvers, ALE/remap/AMR implementation, and widened machine-arithmetic certificate scope.
