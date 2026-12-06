# KERNEL-UNIFY U2 · Component-indexed reconstruction at the state lift

**Decision requested.** Freeze an additive lift interface for the component-specific supplied
factors in the [U2 contract](KERNEL-UNIFY-U2-proposal.md). The independently frozen
[coupled rational control](https://github.com/rois1995/CFD_Lean/blob/4c9db75e57d98ff5c30e8a503b69e2d261f84781/benchmarks/ReviewCases/md_unify_2d_oracle.py)
supplies separate limiter factors for the two components at each cell. This amendment supplies
the component selection required by KU2-L and KU2-R in the paired [result map](KERNEL-UNIFY-U2-results.json). The current
`ScalarReconstruction m` receives scalar values, the cell and the incidence. The lift
applies a single such function to each component, so that function cannot identify which
supplied factor to read.
For example, two identical scalar component fields can have cell mean 1 and east-neighbor mean 3
on the Cartesian two-by-two grid. At that cell's east face, supplied factors 0 and 1 require
traces 1 and 2. A scalar reconstruction called with identical arguments returns identical traces.

## Principles compliance

Apply [Principles §§3–5](../roadmap/PRINCIPLES.md#3-be-discretization-agnostic-at-the-right-level)
at the state-lift layer. Reconstruction uses the selected scalar coordinates and mesh
stencil. Apply [Principles §§8–10](../roadmap/PRINCIPLES.md#8-conservation-and-admissibility-are-first-class-global-invariants)
to the whole-cell fallback and time progression. This change instantiates the state view
within the existing FV lift from [Sequencing §5](../roadmap/SEQUENCING.md#5-extensible-pde--physical-model-capability-architecture).
The same per-cell implementation continues to serve scalar and vector states.

## Interface and semantics

Keep the existing `ScalarReconstruction`, `liftCells` and `lift` types. Expose a dependent
family of scalar reconstructions to the same lift implementation.

```lean
abbrev ComponentReconstruction (m : Mesh α) (S : Type) :=
  (coordinates : Components α S) → Fin coordinates.count → ScalarReconstruction m
```

Add `liftCellsWithComponents` and `liftWithComponents` with that family in the existing scalar
parameter position. First select the coordinate view using the model's variable map and whole
cell stencil, with the supplied default view when the model uses no map. Then choose the scalar
reconstruction using the selected view and component index. Keep the existing incidence walk,
component packing, whole-cell admissibility check and fallback to the mean. Implement the existing
scalar lift through the new entry points with `fun _ _ => reconstruct`.

For the coupled control, use the fixed two-component conserved view. The configured factor field
is indexed by cell and by component of that view. It is captured once for the tableau. At every FE
input, reconstruct each component with its supplied field and the raw gradient recomputed on that
stage input. A branch using a model-specific variable map supplies its factor data in the selected
view and checks correspondence before accepting its case. Native legacy scalar calls use the
constant family and keep their operation order.

## Acceptance checks

Prove the old scalar lift and its stored readout equal the constant-family specialization for all
previous inputs, including paired fallback. The U2 rational test uses both Cartesian and sheared
two-by-two grids, separate factor fields, coupled transfers, and zero, fresh and stale inputs.
Check every recorded stage and the reference amount balance. Preserve the existing U1 source and
type pins and all legacy replay outputs. The later U2 driver amendment still governs native dispatch.
