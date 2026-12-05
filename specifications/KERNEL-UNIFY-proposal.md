# KERNEL-UNIFY U0 · Layered numerical kernel

**Decision requested.** Independently freeze this architecture and its [result map](KERNEL-UNIFY-results.json)
against the PR head after Integration CI passes. The source inventory is based on
[`develop` at `d83304f2c86598f68da839b4a7f364038d33a14d`](https://github.com/rois1995/CFD_Lean/tree/d83304f2c86598f68da839b4a7f364038d33a14d).
U0 authorizes a design review. U1–U5 each require a scoped proposal, independent freeze, implementation and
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
| [§2](../roadmap/PRINCIPLES.md#2-separate-pde-semantics-discretization-execution-and-machine-arithmetic), [§7](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable), [§8](../roadmap/PRINCIPLES.md#8-conservation-and-admissibility-are-first-class-global-invariants), [§11](../roadmap/PRINCIPLES.md#11-exact-real-floating-point-and-optimized-results-are-different-claims), [§13–14](../roadmap/PRINCIPLES.md#13-parallelism-and-repartitioning-live-below-numerical-semantics), [§18](../roadmap/PRINCIPLES.md#18-arithmetic-precision-belongs-to-the-execution-backend) | Separate layer laws, exact-real refinement, operation-order equality and backend certificates. U5 composes layer enclosure laws and keeps each certificate's accepted hypotheses and run provenance. |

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
| Original 1D Burgers MUSCL | [MusclKernel](../CFDLean/Exec/MusclKernel.lean) predates the 15 selector arms. E0b-K has separate minmod slopes, traces, FE, SSPRK2 and SSPRK3 over `Scalar` alone. LimiterKernel, EulerTraces and the E0b/E0c/FVNA verification paths depend on this module. |
| 1D Euler | First order uses [FV1D.Model](../CFDLean/Exec/FV1D.lean) and its uniform/graded updates. [EulerReconstruction](../CFDLean/Exec/EulerReconstruction.lean) has the minmod width expression and WENO via `wenoCell`, then explicit reconstruction of three columns. `UnifiedMUSCL` separately builds three columns for other limiters and already proves a minmod correspondence. Both feed `reconstructedStep` with paired fallback. `eulerBlend`, `eulerSsprk2Step` and `eulerSsprk3Step` repeat the scalar SSP structure. [FV1DDriverStages](../FV1DDriverStages.lean) also spells out composition to observe intermediate states before the driver dispatches the full step. |
| Time and interval checkers | [IntervalLimiter.auditedStep](../CFDLean/Exec/E1/IntervalLimiter.lean) repeats FE, SSPRK2 and SSPRK3 in `Except Failure`. [EulerInterval.auditedEulerStep](../CFDLean/Exec/E1/EulerInterval.lean) repeats FE and SSPRK3 in that monad and stores each FE and blend output. Both audit each FE input. [IntervalTrajectory](../CFDLean/Exec/E1/IntervalTrajectory.lean) adapts the existing first-order Burgers FE and SSPRK3 to the interval backend. These paths share the timetable and keep backend-specific checks and storage at its operations. |
| 1D advection | [ScalarAdvection](../CFDLean/Schemes/ScalarAdvection.lean) and `ScalarMUSCL` provide mathematics. `fv1d` only dispatches Burgers and Euler. The executable advection instance is new. |
| Periodic 2D | [PeriodicMUSCL](../CFDLean/Exec/PeriodicMUSCL.lean) couples advection upwind to LR-A1 gradients, Barth–Jespersen factors, traces, transfers, scatter and SSP. [PeriodicBurgers](../CFDLean/Exec/PeriodicBurgers.lean) reuses the gradient/trace helpers, repeats explicit-factor trace assembly and transfer/FE wiring, and exposes `ssprk2With` and `ssprk3With`. Its Rusanov dissipation also feeds the stage CFL rate calculation. |
| Indexed 2D fixtures | [FixedMesh](../CFDLean/Exec/FixedMesh.lean) already shares transfer, scatter and update for upwind scalar and first-order Euler on triangles and patch, including prescribed exterior states. [Euler2D](../CFDLean/Exec/Euler2D.lean) already adapts `FV1D.face` to an oriented area using a four-component state. Periodic Euler has no accepted executable branch. |

Reuse `limiterSlope`, `wenoCell`, the geometry and scalar reconstruction correspondences, `FV1D.Model`,
fixed-mesh scatter, and the existing SSP combinators and theorems where their signatures fit.
The inventory includes [both 2D adapters](../FV2Main.lean) and [Burgers CFL observation](../FV2Burgers.lean).

## Six FV layers and their contracts

The [signature appendix](#signature-appendix) fixes the interface shapes. U1 introduces the pieces needed by 1D,
and U2 tests the same interfaces in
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
3. **State lift and admissibility.** Keep `S` abstract and require a finite component view for
   reconstruction. Its pack/unpack laws identify the chosen coordinates with the original state. A scalar uses
   `Fin 1 → α`, 1D Euler uses `Fin 3 → α`, fixed 2D Euler uses `Fin 4 → α`, and future 3D Euler would
   use `Fin 5 → α`. Structured states can supply the same view. Reconstruct each component at each stage and
   assemble the state before evaluating flux.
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
   `ScalarSign α`, comparisons and square root only where required. In particular minmod uses `Scalar` alone. The same trace pair and dissipation feed the
   Burgers CFL observer. Future flux alternatives plug into this layer.
5. **Residual and scatter.** Iterate the mesh's ordered faces, obtain one transfer per face, then accumulate each
   interior transfer with opposite signs at owner and neighbor and each boundary transfer with its outward sign.
   The mesh view supplies incidences, measures, stencil data and boundary tags. Boundary realization gets the
   interior trace and prescribed exterior data. Return integrated residual `R : Time → Field S → Field S`. Time reaches
   the boundary realization and later source terms. Current instances ignore it. Division by volume belongs to the
   FV inverse mass. Use the existing periodic gather difference in 1D and ordered fixed-mesh
   scatter in 2D as implementations of the signed incidence reduction. The algorithm consumes the same contract in
   each dimension and sees no coordinate count. Preserve both incidence contributions for a periodic self-face
   when a legacy 1D kernel admits a single cell.
6. **Time.** Expose `R` and inverse mass to form FE. One monadic interpreter runs the FE, SSPRK2 and
   SSPRK3 Shu–Osher tableaux on fields of one fixed context. Each tableau defines its own stage labels. SSPRK2 blends `half*u + half*E(E(u))`. SSPRK3 forms
   `w = threeQuarters*u + quarter*E(E(u))` and returns `third*u + twoThirds*E(w)`. For time-dependent operators,
   FE stage times are `t` for FE, `t, t + dt` for SSPRK2 and `t, t + dt, t + dt/2` for SSPRK3. Each stage
   uses the same `dt` and reconstructs its input anew. An FE or blend hook may observe, store or validate its
   result, and a failed input audit stops the schedule before that FE evaluation and all later work. Use `Id`
   for pure execution, the driver's state/error monad for CFL checks, and `Except Failure` for interval audits.
   Hook labels distinguish FE inputs/outputs and intermediate/final blends, including all five SSPRK3 outputs.
   Keep `storeEuler` around both FE and blend results in E1E. Compare failure values and observation order as well
   as successful results. The legacy driver's deferred final FE and separate final state check remain observable
   at the same points. Adaptive/fixed timestep policy, clocks, CFL validation, diagnostics and I/O sit above the schedule.

### Arithmetic and proof boundary

Use a closed `ArithmeticProfile` enum. Internal layer selectors are determined by its cases. The generic loops
never branch on model names, dimensions or reconstruction selectors to pick arithmetic expressions. The legacy
compatibility adapter picks one enum case for an accepted route. New instances use `.canonical`, including 1D
advection, periodic 2D Euler and future 3D instances, on every supported mesh. Public constructors select
`.canonical` and expose no profile argument. The profile type, selectors and entry points that accept legacy cases
are internal to the kernel and its compatibility adapters. New instances use only the public constructors.
Upwind is a transfer algorithm, so its `0 ≤ a · S` tie test is the same wherever that algorithm is selected.

| Profile constructor | Frozen routes | MUSCL stencil arithmetic | Rusanov ordering | Residual and FE ordering |
| --- | --- | --- | --- | --- |
| `.canonical` | All new instances, existing periodic 2D upwind and fixed 2D scalar upwind | Geometry-aware | `half * (F(l) + F(r)) - (speed * half) * (r - l)` componentwise on projected physical fluxes | Ordered signed scatter from zero, followed by `u - scale(dt / volume, R)` |
| `.uniformBurgers` | Uniform Burgers first order and MUSCL, including E0b-K and the matching E1 baselines | Unscaled value differences | Divide the sum of physical fluxes and the speed by `two` | Gather `out - in` without leading zero, followed by `u + dt * (-R / dx)` |
| `.gradedBurgersMUSCL` | Explicit-width Burgers MUSCL, including explicit equal widths | Scale each difference by the legacy adjacent-width expression | Divide the sum of physical fluxes and the speed by `two` | Gather `out - in`, followed by `u - scale(dt / volume, R)` |
| `.fv1d` | Burgers explicit-width first order and WENO on either selector, plus 1D Euler on both selectors for all reconstructions and the generic FV1D/FVA and reconstructed wrappers at their original assumptions | Width-scaled differences for Euler MUSCL, even with implicit uniform widths | `FV1D.face` multiplication by the supplied half and `speed * half` with that operand order | Gather `out - in`, followed by `u - scale(dt / volume, R)` |
| `.periodicBurgers2D` | Periodic 2D Burgers in all modes including supplied factors | LR-A1 and Barth–Jespersen with scale before the trace dot product | Project along the supplied Burgers direction after dividing the sum of unprojected fluxes by `two`. Divide integrated dissipation by `two`. | Canonical scatter and update |
| `.fixedEuler2D` | First-order Euler triangles and patch, including exterior transfers and E2 flux | First order reads the means | `FV1D.face` with half evaluated as `1 / 2` at the legacy arithmetic assumptions | Canonical scatter and update |

First order and WENO ignore the MUSCL column. The legacy unit-area `FV1D.face` API supplies its original
`half` as a coefficient through its adapter. The periodic Burgers projection gets the pre-projection scalar
flux and oriented direction from its existing physical model, with the placement of that projection fixed by the
enum. These compatibility cases preserve signed zeros, operation and operand order, and interval evaluation.
Where the old signatures have weaker assumptions than the driver (such as minmod without `ScalarSign`, and the
generic FV1D and E2 operations with individually required primitives), equality is stated at those assumptions.
Use only the capabilities consumed by the chosen operation.

Publish the profile crosswalk with the U1/U2 equalities. Adding an enum case requires its own design amendment and
Principles compliance review before freeze. U4 may retire cases as their callers and pins are removed, and may
only retire cases. Profile values are internal compatibility selections, outside driver options and user input.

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
| 9. Certificates | Generic layer laws, instance hypotheses and specialized results. The U5 engine composes backend enclosure laws and runs interval, restart or shadow drivers over the operator and monadic time schedule. Model-specific stability bounds and existing E1 statements stay at their instance boundaries. |
| 10. Adaptation | Indicators read the operator and model above level 4, with later access to adjoints. Marking chooses changes to connectivity, local degree or geometry for h, p, hp or r adaptation. First-class transfer relates two mesh/space pairs and carries conservation/admissibility certificates as applicable. FV/DG can use conservative remap, and FEM projection or interpolation. Transfer at an adaptation event and restart time stepping in the new context. An SSP stage never mixes spaces. |

- **M1–M5 median-dual Euler.** The primal mesh retains its nodes and cells. The nodal space associates one
  conservative state with each vertex's median-dual volume. M1–M5 provides a level 4 operator directly. Its
  local kernels assemble on dual faces and boundary patches, with dual volume mass and the existing conservation
  bookkeeping. This operator consumes Euler physical capabilities and the common time interface.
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
  U2's periodic sheared mesh is a runtime mesh value with a derived finite index view. The nonuniform refined mesh
  with subfaces is a second value of the same mesh view type. Rebuild seam and incidence data, obtain a new space
  and field, recompute the timestep limit and restart on that pair. Second-order adaptive LR-A1 needs a defined
  stencil and correspondence across coarse/fine subfaces before its first step. A future adaptive FV proposal supplies its own reconstruction and CFL laws.

## Instances, equality witnesses and inherited claims

| Stage | Instance coverage |
| --- | --- |
| U1 | Periodic 1D implicit uniform and explicit-width meshes, including explicit equal widths. Burgers and Euler with first order, accepted MUSCL limiter family and WENO-JS5, with FE/SSPRK2/SSPRK3. Add constant-velocity scalar advection using the same options and a case-file route. U1 scopes its new scientific claims and controls. |
| U2 | Periodic Cartesian and sheared 2D with upwind advection or Rusanov Burgers. Cover first order, unlimited and Barth–Jespersen MUSCL, FE/SSPRK2/SSPRK3 and the supplied-factor view, which retains the same caller-supplied factor field at every FE evaluation. Fixed 2D triangles and patch use the existing first-order upwind and Euler Rusanov fixture paths, including their prescribed exterior states. |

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
| Burgers B*/E0* and FVN/FVNA | Cover `rusanov`, periodic and explicit-width first-order and limiter slopes/traces/fluxes, original FE and SSP arrays and their iterations. In particular, prove `CFDLean.Exec.slopeAt`/trace and `musclEulerStepArray`/`musclSsprk2StepArray`/`musclSsprk3StepArray` witness equalities at the uniform minmod instance, under `Scalar` alone. Use the layer equalities for [Burgers accepted statements](Burgers-B0-results.json) through B1/B2/B3/B3b/B4 and E0/E0b/E0c, and [FVN](FV1D-nonuniform-results.json) and [FVNA](FV1D-nonuniform-array-results.json). Keep model-specific stability, TVD, contraction and restart hypotheses, weighted amounts and uniform reductions. |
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
their pins until the applicable amendment clears them. U3 re-pins kernels by equality. U5 rebinds checkers to
the engine. If both changes are ready for a milestone, submit them together in its single amendment and replay
both sets of controls on that head. Use a separate checker-binding amendment only if the kernel migration must
land first. The phased path still preserves the statement and archived evidence at both reviews.

| Amendment | Pin inventory and required bridge |
| --- | --- |
| E1 baseline | [One-step results](E1-results.json) and [acceptance](../reviews/E1/Acceptance.md), plus the separately scoped [trajectory experiment](E1-trajectory-experiment-results.json). Preserve the historical experiment checkpoint. Bridge the accepted uniform Burgers FE and its operation-level native comparison. |
| E1P | [Results](E1P-results.json). Uniform first-order Burgers FE, each accepted step word, exact reference and accumulated weighted L¹ propagation. Include the verifier's inherited revision/source checks. |
| E1S | [Results](E1S-results.json). Reuse E1P FE correspondence and bridge the five SSPRK3 stage/combination outputs and checker/structured evidence with one frozen timestep. |
| E1M | [Results](E1M-results.json). Replace kernel and inherited E1 source pins via equality of the existing uniform limiter, traces, flux and FE arithmetic. Relate the one-step checker to the shared FE schedule with its current preconditions, arithmetic audit and native comparison. |
| E1I-B | [Results](E1I-B-results.json). Re-pin first-order Burgers FE/SSPRK3 with a bridge from `IntervalTrajectory.Method.step` and its interval adapter to the shared schedule, preserving decoded words, stage enclosures, comparison/decoder checks and rejected steps. |
| E1I-M | [Results](E1I-M-results.json). Bridge uniform limiter FE/SSPRK3 (and the internal SSPRK2 schedule witness) through `auditedStep` with equality in `Except Failure` and stage enclosures at the accepted hypotheses, and verify pinned case generator, driver and oracle dependencies against the same case-only evidence boundary. |
| E1E | [Results](E1E-results.json). Bridge `auditedEulerStep` for first-order uniform Euler Rusanov FE/SSPRK3 with equality in `Except Failure` and the same output storage, including speed and square root, state packing and the public enclosure admissibility premise. Verify driver, interval, toolchain and oracle pins at the original domain. |
| E1W-B | [Results](E1W-B-results.json). Bridge uniform first-order Burgers FE and SSPRK3, including five stage outputs, weighted budget and gate fixtures. Verify the pinned dependency set and compiled checker. The Euler characteristic-basis work on develop is a [study](../references/E1W-E-study.md) with its own archived replay, outside the accepted certificate amendments. |

## U5 generic certificate engine

**Backends.** Reuse the dyadic interval `Scalar (Eval p)` and its checked `ScalarSign` adapter. Add a
high-precision shadow backend implementing the same `Scalar` and checked `ScalarSign` capabilities. Its point
values use a specified finite dyadic
precision and rounding rule. The interval evaluation of its scalar operations bounds each local defect against
the real expression. Branch decisions use the checked enclosure, since the rounded point alone does not
certify the reference sign. The [E1W-E study](../references/E1W-E-study.md)
provides the candidate shadow method and controls for a later compiled Lean implementation.

**Layer laws.** Parameterize inclusion by the backend relation to the real reference. Prove once per generic
layer that successful evaluation preserves enclosure when its scalar primitives, constants and checked decisions
do. State the instance premises for geometry data, model operations (including square root and admissibility),
boundary data and coordinate maps. Lift the scalar relation componentwise through reconstruction and state
assembly. Compose flux, residual/scatter and mass/FE inclusion with the labelled tableau. At sign-dependent
branches, audit the actual operand before using the Boolean `ScalarSign` result, as
[`auditSign` does in E1I-M](../CFDLean/Exec/E1/IntervalLimiter.lean). A returned decision must agree with the
reference throughout the input enclosure. Reject undecided signs and unsupported arithmetic domains, including
uncertain decisions affecting upwind or fallback selection. A failed stage emits no success certificate.

**Drivers.** The checker consumes a `SemiDiscrete` operator through its FE and tableau actions, or any step
operator with the same successful-step inclusion contract. The monadic schedule in the appendix already exposes
all the stages needed for audit, evidence and replay. Drivers own the following policies, with backend precision,
budget and the operator's admissibility domain explicit.

| Technique | Required checker evidence |
| --- | --- |
| Direct interval | Propagate the full input enclosure through the shared step and check the claimed bound or successor enclosure. |
| Restart | Enclose the one-step image at the supplied restart center to bound the local defect. The model/operator instance must supply a checked contraction or Lipschitz bound in the chosen norm on the applicable box, with any norm change and SSP stage premises. Add the defect to the propagated prior radius. |
| Shadow | Check each supplied high-precision successor with local interval defects and a certified restart or propagation bound. Compare the decoded binary64 state to the checked shadow, add the certified shadow error, and validate the claimed budget and native successor replay at the required prefixes. |

Move accepted E1 checkers onto the relevant engine drivers through the U3/U5 amendments. Keep their statement
types, budgets, accepted domains, failure behavior and word/stage evidence. Rebind the checker and pins through
the equality and inclusion witnesses. E1W-E implementation may start after U1 once the required engine pieces are
available, on those generic pieces and under its own freeze. Its study evidence does not freeze a certificate or
extend the scope of any accepted E1 result.

## Stages and acceptance gates

| Stage | Proposed gate |
| --- | --- |
| U0 · Architecture | Review the map, paper checks, arithmetic expressions, crosswalk requirements and staging at the exact proposal head. Freeze only after CI and independent review confirm the architecture can support all listed instances and pins. |
| U1 · 1D | Compile the 2D-facing interface shapes in the appendix for oriented areas, face iteration and dependent run state, even with only 1D instances. Implement the six layers exercised by 1D, their equalities and generic/model proof routes. Migrate `fv1d` dispatch and its stage observations. Compare baseline and candidate binaries on every committed runnable 1D case from the frozen baseline, including benchmark cases, covering all supported legacy mesh/reconstruction/time routes and failure controls from the existing regression suite. Exercise the new advection case through the driver with an independent exact reference. |
| U2 · 2D | Instantiate the frozen interfaces for periodic and fixed indexed meshes. Flag any interface change as a U0 amendment for independent review before implementation. Migrate both `fv2d` routes. Run inherited controls and the coupled ℚ control above. Extend the [native replay](../scripts/replay_fv2d_continuity.py) to compare eight advection, seven Burgers and four indexed fixture cases at this baseline, plus the later-stage Burgers CFL stop including partial output. Freeze the complete case list against U2's implementation baseline. |
| U3 · Kernel pins | Re-pin each E1 milestone through its kernel equalities and independent amendment review. Combine the U5 checker rebind in that amendment when both are ready. |
| U4 · Cleanup and documentation | Remove superseded bodies after checking imports, native call sites, bridges, trust pins and verifier references, including any pending checker rebinds. Preserve compatibility names required by accepted statement types. Fold in the documentation deliverables below. |
| U5 · Certificate engine | Implement and independently verify interval and shadow arithmetic, layer inclusion and generic direct interval, restart and shadow drivers. Accept the E1 checker rebindings on unchanged statements with original and negative replays. Build E1W-E on the engine after U1 under a separate frozen scope. |

The dedicated model-extension documentation work is part of U4.

- Add a paragraph to [Principles §17](../roadmap/PRINCIPLES.md#17-new-equation-systems-enter-through-capabilities-not-solver-clones)
  for dimensions. Each dimension uses one generic kernel for all models, with the shared layers across
  dimensions and a geometry view for each mesh. Explain that 2D periodic advection packaged the flux with
  reconstruction and Burgers repeated transfer and update wiring, which motivated extracting the generic layers.
- Add a **Models and dimensions** heading in [AGENTS.md](../AGENTS.md). Name the actual generic kernel and
  instance modules landed in U1/U2, then require contributors to generalize the existing path first with equality
  theorems when a capability is missing and add the model as an instance.
- Record in [Sequencing §4](../roadmap/SEQUENCING.md#4-general-fixed-control-volume-geometry) that the first
  3D kernel PR uses the generic layers and includes advection, Burgers and Euler as instances from that PR.
  Update [ARCHITECTURE](../ARCHITECTURE.md) and [CONCEPTS](../docs/CONCEPTS.md) to show where those extension
  points live. The contributor freeze gate is part of U0.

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

## Signature appendix

These are Lean-style interface sketches. Universes, finite enumeration laws, validity proofs, backend typeclass
arguments and concrete array representations are omitted here. The runtime dependencies and operator arguments
are part of the U0 freeze. Names in the sketches describe interfaces and reserve no theorem declarations.

### Runtime mesh, space and field

```lean
structure Mesh (α : Type) where
  Cell Face Edge Node Incidence Point Area BoundaryTag : Type
  cells : Array Cell
  orderedFaces : Array Face
  nodePosition : Node → Point
  cellNodes : Cell → Array Node
  faceEdges : Face → Array Edge
  measure : Cell → α
  area : Face → Area
  incidentCell : Incidence → Cell
  incidences : Cell → Array Incidence
  owner : Face → Incidence
  neighbor : Face → Sum Incidence BoundaryTag

structure Space {α : Type} (m : Mesh α) where
  Dof : Type
  LocalDof : m.Cell → Type
  localDofs : (c : m.Cell) → Array (LocalDof c)
  restriction : (c : m.Cell) → LocalDof c → Array (Dof × α)

abbrev Field (m : Mesh α) (s : Space m) (U : Type) := s.Dof → U
abbrev RunState (α U : Type) := Σ m : Mesh α, Σ s : Space m, Field m s U

structure Stencil (m : Mesh α) (Geom : Type) where
  samples : m.Cell → Array m.Cell
  geometry : m.Cell → Geom
```

The left incidence fixes orientation. Each interior face carries its right incidence as a separate slot even when
another slot references the same cell. A boundary face carries its tag. Mesh witnesses establish enumeration coverage,
ownership, orientation and measure assumptions and relate stencil/offset data to geometry. Concrete 1D and 2D
views derive their `Fin` indices from values and can omit entities unused by their operators. Cell-centered FV fixes
one DoF per cell with identity restriction. Other spaces may supply several local DoFs per cell, shared global
DoFs, or a weighted restriction for constraints. Later spaces can index the same local DoF and weighted restriction
mechanism by faces or edges as needed. A stencil is mesh-indexed geometry data, with a payload specific
to the reconstruction method (for example 1D widths and neighbor order or LR-A1 seam samples and offsets).

### Explicit finite volume and the model

```lean
structure Components (α S : Type) where
  count : Nat
  pack : (Fin count → α) → S
  unpack : S → Fin count → α

abbrev VariableMap (α S : Type) := Components α S
-- The map's packing and unpacking are evaluated in the target cell's frozen stencil context.

structure Model (α Area S : Type) where
  zero : S
  add sub : S → S → S
  scale : α → S → S
  flux : Area → S → S                   -- integrated physical flux
  speed : Area → S → S → α              -- integrated pair speed
  admissible : S → Prop
  testAdmissible : S → Bool
  variableMap : Option (Array S → S → VariableMap α S)

abbrev CellField (m : Mesh α) (S : Type) := m.Cell → S

limiterSlope : Limiter → α → α → α
bjCandidate : (one lo mean hi increment : α) → α

-- A scalar method is an instance. Configuration includes its stencil and method parameters.
-- Return the scalar traces on the target cell's incidences, in that cell's slot order.
abbrev ScalarReconstruction (m : Mesh α) :=
  (u : CellField m α) → (c : m.Cell) → (i : m.Incidence) → α
muscl1D : ArithmeticProfile → Stencil m WidthGeometry → Limiter → ScalarReconstruction m
wenoJS5 : Stencil m WidthGeometry → (epsilon : α) → ScalarReconstruction m
muscl2D : Stencil m SeamGeometry → FactorMode → ScalarReconstruction m

lift : Model α m.Area S → Components α S → ScalarReconstruction m →
  (stencilCells : m.Cell → Array m.Cell) → CellField m S → m.Incidence → S

abbrev NumericalTransfer (α Area S : Type) := Area → S → S → S
rusanov : ArithmeticProfile → Model α Area S → NumericalTransfer α Area S
upwind : (normalVelocity : Area → α) → NumericalTransfer α Area α

abbrev ExteriorTrace (T : Type) (m : Mesh α) (S : Type) :=
  T → (f : m.Face) → m.BoundaryTag → (interior : S) → S
transfers : NumericalTransfer α m.Area S → ExteriorTrace T m S →
  T → (m.Incidence → S) → m.Face → S
scatter : ArithmeticProfile → Model α m.Area S → (m.Face → S) → CellField m S
fvResidual : ArithmeticProfile → Model α m.Area S →
  (CellField m S → m.Incidence → S) → NumericalTransfer α m.Area S →
  ExteriorTrace T m S → T → CellField m S → CellField m S
```

The signatures with an explicit profile describe internal kernel and compatibility-adapter calls.
The lift evaluates only slots belonging to the target cell, and runs its model test on assembled state traces
before choosing which set to return. The optional model map takes the ordered stencil states and target mean,
then supplies coordinates for that whole stencil. It has the same pack/unpack contract as the default view. Legacy coefficient and projection data in the
profile table are supplied by the relevant compatibility adapters. Transfer and scatter share the face-indexed
result, so CFL and other observations can read the same ordered traces or transfers. Current FV needs only the
model fields above. Other physics capabilities and operator terms can be introduced with a consumer.

### Semi-discrete operator, time and adaptation

```lean
structure SemiDiscrete (T X : Type) where
  residual : T → X → X
  solveMass : T → X → X

inductive StageOp (α : Type) (prior : Nat) where
  | fe (abscissa : α) (input : Fin prior)
  | blend (a : α) (left : Fin prior) (b : α) (right : Fin prior)

structure ShuOsherTableau (α : Type) where
  count : Nat
  instruction : (k : Fin count) → StageOp α (k.val + 1)
  output : Fin (count + 1)

abbrev FEAction (M : Type → Type) (Stage T X : Type) :=
  Stage → (time dt : T) → X → M X
abbrev BlendAction (M : Type → Type) (Stage α X : Type) :=
  Stage → α → X → α → X → M X
advanceFE : SemiDiscrete T X → (time dt : T) → X → X
advanceFV : ArithmeticProfile → (m : Mesh α) → Model α m.Area S →
  SemiDiscrete α (CellField m S) → (time dt : α) → CellField m S → CellField m S
runTableau [Monad M] : (tab : ShuOsherTableau α) →
  FEAction M (Fin tab.count) T X → BlendAction M (Fin tab.count) α X →
  (time dt : T) → X → M X
feTableau ssprk2Tableau ssprk3Tableau : ShuOsherTableau α
-- fe, ssprk2 and ssprk3 specialize runTableau to these values.

abbrev Transfer (m n : Mesh α) (s : Space m) (r : Space n) (U : Type) :=
  Field m s U → Field n r U

structure CertifiedTransfer
    (beforeAmount : Field m s U → V) (afterAmount : Field n r U → V)
    (beforeAdmissible : Field m s U → Prop) (afterAdmissible : Field n r U → Prop) where
  apply : Transfer m n s r U
  preservesAmount : ∀ u, afterAmount (apply u) = beforeAmount u
  preservesAdmissibility : Option (PLift (∀ u, beforeAdmissible u → afterAdmissible (apply u)))
```

Here `X` is the field on the current mesh/space and `T` supports addition and scaling by the tableau's
coefficients. The autonomous legacy adapters can ignore stage time.
The reference FE update applies `dt` to the mass-solved residual and subtracts it from the input. `advanceFV`
implements that law over the real reference using its fixed arithmetic profile for the executable form.
`solveMass` divides by cell volumes for FV and can solve a coupled mass matrix for FEM. Tableau slot zero is the
input. Each instruction produces one labelled output and may read only previous slots. FE calls use the specified
stage time and the fixed step size. The interpreter evaluates each listed blend once, with the given coefficients
and operand order. Hook actions can audit or store those inputs and outputs, and failure short-circuits the
schedule. The five SSPRK3 outputs are three FE results and two blends. Drivers own timestep choice and final
post-step checks. U5 can use the same hooks for stage enclosures, local defects and rejection without a second
stage loop.

Indicators can query `SemiDiscrete` and the model. The adaptation action selects a new mesh/space and uses a
first-class transfer. For conservative FV/DG transfer the amount functional is the componentwise sum of
measure times mean, or the corresponding integral of DG polynomials. FEM can supply the applicable integral
functional. An interpolation that makes no conservation claim uses the underlying `Transfer` type. Time stepping
resumes with an operator on the resulting dependent run state.

### Paper checks against the signatures

| Check | Fields and operations used | FV interfaces unused in the check |
| --- | --- | --- |
| M1–M5 | Primal nodes/cells and incidence geometry identify nodal DoFs and dual boundary patches. Euler supplies physical flux and state operations. Dual transfers implement `SemiDiscrete.residual` directly and dual volumes supply `solveMass`. Time hooks consume that operator. | The primal FV stencil, scalar lift, FV scatter and the compatibility profiles. The check requires no adaptation transfer. |
| DG p = 0 | Cell faces, oriented area, measure and boundary tags, one local DoF with identity restriction, and the same model, transfer and exterior data. DG instantiates `SemiDiscrete` with element mass and the constant-test residual. The common time hooks run the equality witness at each stage. | Limiter and variable map hooks are unused. DG assembles its residual directly. FV first-order traces and scatter appear on the comparison side. |
| Continuous P1 FEM | Mesh nodes, element connectivity and boundary tags, local basis DoFs with shared global indices and weighted restrictions where constrained. Scalar advection supplies the physical capability, element integrals implement `residual`, and the assembled mass solve feeds the time hooks. | The FV stencil, lift, interface transfer profile and scatter. Weak boundary terms are internal to the FEM residual. |
| Periodic 2D h-refinement | Two runtime `Mesh` values use the same cell/face/incidence, measure and area fields with updated seam data. The two cell-mean spaces give the domain and codomain of `Transfer`. Its certified result builds a new `RunState` for FV residual, mass and time. | The first step on the refined mesh can use first-order traces. LR-A1 stencil data across coarse/fine subfaces and its second-order correspondence are deferred. |
