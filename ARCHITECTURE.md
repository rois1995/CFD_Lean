# Architecture

See the [generated architecture graph](docs/ARCHITECTURE-GRAPH.md) for direct Lean imports and the
[capability map](docs/CAPABILITIES.md) for the evidence behind each supported scope.

[CFDLean.lean](CFDLean.lean) is the public library umbrella. Use the smallest relevant import when adding a module.
The folder describes the module's primary concern. Declaration namespaces can span folders. For example,
`CFDLean.Num` covers several numerical-core layers and `CFDLean.Burgers` covers both physics and schemes.
The [MR layout record](specifications/MR.md) and its [path map](specifications/MR-paths.json) locate moved files.
For inherited theorem types, see the [v4.36 port notes](evidence/port-types.md) and the [pinned type map](specifications/MC-port-types.json).

## Where should this code go?

| If the definition or proof is about… | Start here |
|---|---|
| Algebra, analysis or coordinates shared across methods | [Foundations](CFDLean/Foundations/) |
| A PDE state, physical flux or model-specific algebra | [Physics](CFDLean/Physics/) |
| Cell or face geometry, volumes, orientations or connectivity | [Geometry](CFDLean/Geometry/) |
| An operator reusable across numerical fluxes, such as periodic finite volume or reconstruction | [Discrete](CFDLean/Discrete/README.md) |
| A reusable entropy certificate, flux identity or entropy production | [Entropy](CFDLean/Entropy/) |
| A selected numerical flux, boundary algorithm or assembled scheme | [Schemes](CFDLean/Schemes/README.md) |
| A time update or a composition of time steps | [Time](CFDLean/Time/) |
| A computable kernel, arithmetic instance or refinement theorem | [Exec](CFDLean/Exec/README.md) |
| A statement or proof tied to a specific paper | [Papers](CFDLean/Papers/) |
| A trusted challenge statement or its proof bridge | [Verification](CFDLean/Verification/) and [Challenges](Challenges/) |

## Extending the shared finite-volume kernel

| Extension | Shared interface and exercised path |
|---|---|
| Model and state | [`FV.Model` and `Components`](CFDLean/Exec/FV/Kernel.lean) supply state operations, physical flux, speed, admissibility and component access. See the 1D [advection](CFDLean/Exec/FV/Instances/Advection.lean), [Burgers](CFDLean/Exec/FV/Instances/Burgers.lean) and [Euler](CFDLean/Exec/FV/Instances/Euler.lean) instances, the [periodic 2D scalar models](CFDLean/Exec/FV/Periodic2DCompatibility.lean), and the [indexed 2D Euler adapter](CFDLean/Exec/FV/Fixed2DCompatibility.lean). |
| Mesh and field | [`FV.Mesh`, `Space` and `cellSpace`](CFDLean/Exec/FV/Mesh.lean) connect cell means to oriented faces, incidences and volumes. See the [periodic 1D view](CFDLean/Exec/FV/Periodic1D.lean), the [Cartesian and sheared periodic 2D views](CFDLean/Exec/FV/Periodic2DCompatibility.lean), and the [indexed view](CFDLean/Exec/FV/Indexed2D.lean) used by fixed triangle and patch fixtures. |
| Reconstruction | [`ScalarReconstruction` and the component lift](CFDLean/Exec/FV/Kernel.lean) build state traces. Use [periodic 1D MUSCL and WENO](CFDLean/Exec/FV/Reconstruction1D.lean), [periodic 2D gradients and limiting](CFDLean/Exec/FV/Reconstruction2D.lean), or the first-order trace used by the indexed fixtures. |
| Transfer and residual | [`NumericalTransfer`, `ExteriorTrace`, `fvResidual` and `SemiDiscrete`](CFDLean/Exec/FV/Kernel.lean) assemble oriented upwind or Rusanov transfers, signed residuals and volume mass action. Periodic faces use their neighbors. Fixed indexed fixtures supply exterior face states through the [fixed 2D adapter](CFDLean/Exec/FV/Fixed2DCompatibility.lean). |
| Time | [`FV.runTableau`](CFDLean/Exec/FV/Tableau.lean) runs FE, SSPRK2 and SSPRK3 through the same callbacks. The [driver stage binding](FV1DDriverStages.lean) connects FE and blend actions to the stage observations and failure handling. |

Follow the [block extension guide](docs/guides/block-extensions.md) for exact-real contract
witnesses, driver selection and manifest changes.

Trace the native entry points through [`fv1d` physics bindings](FV1DUnifiedDriver.lean), the shared
[`fv2d` periodic binding](FV2Burgers.lean) and the [`fv2d` periodic and fixed dispatch](FV2Main.lean).
For a missing capability, generalize the existing path with equality witnesses for its affected instances,
then add the model or geometry view. The [U1 driver record](reviews/KERNEL-UNIFY/U1-driver-implementation.md)
and [U2 acceptance](reviews/KERNEL-UNIFY/U2-Acceptance.md) show how the equality and native replay gates apply.
The [U4 level inventory](specifications/KERNEL-UNIFY-U4-proposal.md#u0-a1-implemented-and-paper-only-levels)
records which architecture levels are exercised and which extensions are still paper checks.

## Dependencies and proof boundaries

- Keep the PDE model, spatial discretization, time integration and execution distinct. Reuse the periodic grid and
  two-point flux interfaces in spatial operators. Assemble the concrete Burgers or Euler scheme where the selected
  flux and geometry meet. Keep generic SSP composition independent of that choice.
- Read the actual imports when placing code. The folder names do not form a total dependency order. For example,
  [periodic finite volume](CFDLean/Discrete/Periodic/FiniteVolume.lean) consumes the
  [two-point flux interface](CFDLean/Schemes/Scalar/NumericalFlux.lean), and
  [median-dual Roe aggregation](CFDLean/Geometry/MedianDual/RoeAggregation.lean) consumes the selected Roe flux.
- Keep execution dependencies out of the mathematical layers. The array kernels use `Scalar α` and run without
  Mathlib. The refinement modules relate the kernel interpreted over `ℝ` to the exact-real scheme. The native driver
  selects `Float` and handles initialization and I/O. [FVMain.lean](FVMain.lean) ·
  [Arithmetic backend boundary](roadmap/PRINCIPLES.md#18-arithmetic-precision-belongs-to-the-execution-backend)
- Keep trusted statements separate from their bridge proofs. Burgers theorem-only challenges use Mathlib. Execution
  challenges also use the hash-pinned kernel and arithmetic inputs named in [the verifier](scripts/verify.py).
  The default Lake build checks the bridges through the library globs. Comparator targets live in `Challenges/`.
- Keep geometry attached to its discretization. Burgers uses periodic cell averages, while Euler/Roe uses node-centered
  median-dual volumes and explicit boundary patches. Reuse a common lemma or interface where its hypotheses fit both.

See the [concept map](docs/CONCEPTS.md) for concrete files and the [design principles](roadmap/PRINCIPLES.md) for the
longer-term constraints.

The [indexed fixed-mesh kernel](references/MD-scalar-array.md) materializes one integrated transfer per face,
scatters it into cell residuals and reads the local volume in the update. Its exact-real interpretation connects
these array operations to the mathematical geometry independently of the arithmetic backend.

The [first-order 2D Euler adapter](references/MD-euler-fv2d.md) supplies an integrated physical flux and an
area-scaled endpoint speed to the existing Rusanov face operation. Its refinement uses the scalar milestone's
geometry interpretation, signed scatter and Forward Euler update. Both models run through `fv2d`.
