# Proposal for the executable fixed-mesh scalar step

**Decision requested.** Freeze the correspondence of a sequential face-array kernel with one exact-real scalar
upwind step on a fixed 2D mesh. Parent `379a32e542d86cff5b7903c11cb5c4aaae94a0cc` contains [the geometry and relabeling layer](../references/MD-fixed-geometry.md).
The [scalar flux and reference step](../references/MD-scalar-advection.md) and the accepted one-transfer sign
convention supply the mathematical targets. Independent freeze precedes implementation.

## Representation and execution

Store the cell measures in cell order. Store one record per interior face with owner index, neighbor index, and a
pair of oriented area coordinates. Each boundary record has its own owner and outward area pair. Cell states and
prescribed exterior states are separate arrays, in cell and boundary order respectively. The interior record index
identifies the unique oriented transfer for that face. Array order is independent of the model.

The representation relation compares measures, incidence and both area-vector coordinates pointwise to
`FixedMesh.Geometry 2 (Fin n) (Fin ni) (Fin nb)`. It compares the two state arrays to the mathematical field and
exterior data. Other finite labels can first be transported into these index sets using FG-R. Require valid cell
indices and distinct interior endpoints. Array lengths must agree with the arrays they index. The update additionally
requires positive measures. Use bounds-carrying indices or checked construction for the native traversal. An invalid
input must be rejected at that boundary. A valid mesh may have no boundary or no interior transfers. Mesh import and
validation of geometric realizability are outside this contract.

1. Read the owner and neighbor means once per interior record to compute the owner-oriented scalar upwind flux.
   Read the cell mean and prescribed exterior mean for each boundary record. Store the two flux arrays.
2. Start with a zero residual per cell. For each stored interior flux, add it at the owner and subtract it at the
   neighbor. Accumulate each boundary flux at its owner only. Repeated cell indices across records must accumulate
   all contributions.
3. Update each cell with its own measure, one common `dt`, and its assembled residual. Keep topology traversal and
   scatter independent of the scalar model. Model operations provide the oriented flux and the arithmetic on states.
   Later Euler work must reuse that traversal. Fix two area coordinates for this first execution instance.

Use the established arithmetic-polymorphic execution style. Supply zero, addition and subtraction on the residual
state and the scale/update operations actually used. The scalar adapter can choose the upwind side through a sign
test. Precision selection belongs to the backend. The correspondence claims below specialize the same kernel to
exact real arithmetic. They make no rounding or bitwise conservation claim for native floating-point executions.

## Claims to freeze

| ID | Exact-real statement and proof plan |
|---|---|
| FGA-F | For represented inputs the two computed flux arrays represent `ScalarAdvection.interiorFlux` and `boundaryFlux` on every oriented face. Unfold the record reads, two-coordinate dot product and sign branch, including zero speed. |
| FGA-R | Given any represented arrays of integrated transfers, every entry of the sequential scatter result equals `FixedMesh.residual` at the corresponding cell. Prove a loop invariant over the contributions from the processed face records, with opposite signs at the endpoints. The traversal and theorem must also support vector-valued states with exact additive-group operations. |
| FGA-U | The scalar array returned after one common Forward Euler step represents `ScalarAdvection.geometryStep` at every cell of the represented positive-volume geometry. Compose FGA-F and FGA-R with the local update. The scalar weighted balance then follows from the accepted SA-C theorem. |

Keep the mathematical target independent of storage. A gather that re-evaluates fluxes per cell or duplicates the
scalar traversal for a system would fail the intended execution test. An array-of-records layout keeps malformed
parallel index/area lengths out of the internal face loop. A structure-of-arrays layout with explicit length proofs
is an alternative for a later optimization.

## Exact discriminators and exclusions

Check each example in three ways: the independent rational table, the function-valued mathematical step, and the
production array reads, scatter and update. The [existing controls](../benchmarks/ReviewCases/ScalarAdvection.lean)
provide the geometry and reference values. Exercise the production traversal from an executable backend as well.

| Control | Expected checks |
|---|---|
| Two triangles | Interior flux `6`, boundary `(-4,2,25,-2)`, residual `(4,17)`, updated means `(3/2,63/16)`, amount `75/8`. Swapping cell labels must still divide by the corresponding measures `2,1`. |
| Four-cell patch | Interior `(2,4,-2,-4)`, per-cell boundary `(1,9,0,8)`, residual `(1,3,6,8)`, updated means `(7/8,21/8,5/4,3)`, amount `31/4`. Check at least two records contributing to one cell and check the eight distinct boundary records. |
| Structural and degenerate cases | Empty face arrays leave the field unchanged. Check a tangential face with unequal means, shape mismatch, and out-of-bounds ownership whenever raw labels are accepted. |

Parallel reduction order, 2D Euler physics, higher-order reconstruction, a driver, general mesh files, moving meshes
and backend-specific arithmetic certification have later milestones. PR F is a separate freeze for first-order Euler
face fluxes after the scalar array correspondence has been exercised.
