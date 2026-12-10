import CFDLean.Exec.FV.Contracts.IndexedBalance
import CFDLean.Exec.FixedMeshFixtures
import CFDLean.Exec.E1.ExactStep

namespace CFDLean.Verification.ContractsGeometry

open CFDLean.Exec CFDLean.Exec.FV
open scoped CFDLean.Exec.E1

private def triangles : Indexed2D.Topology ℚ 2 1 4 where
  Node := Fin 4
  Edge := Indexed2D.Face 1 4
  nodePosition := (#v[(0, 0), (2, 0), (2, 1), (0, 2)] : Mesh2D.Values (ℚ × ℚ) 4).get
  cellNodes i := if i = 0 then #[0, 1, 2] else #[0, 2, 3]
  faceEdges f := #[f]

private def triangleStep (velocity : ℚ × ℚ) (u : Mesh2D.Values ℚ 2) (ext : Mesh2D.Values ℚ 4)
    (boundary : Mesh2D.Values (Nat × ℚ × ℚ) 4) := do
  let fixture := Mesh2D.Fixtures.triangles (α := ℚ)
  let records ← Mesh2D.decode? (fun v => decide (0 < v)) fixture.volumes fixture.faces boundary.toArray
  let records : Mesh2D.Mesh ℚ 2 1 4 := by simpa [fixture, Mesh2D.Fixtures.triangles] using records
  let flux := upwind (Mesh2D.PeriodicMUSCL.dotPair velocity)
  return Fixed2D.firstOrderStep records triangles (Periodic2D.advectionModel velocity)
    (scalarComponents ℚ) flux 1 (1/8) u ext

private def normals : Mesh2D.Values (Nat × ℚ × ℚ) 4 :=
  (Mesh2D.Fixtures.triangles (α := ℚ)).boundaries.toVector

example : triangleStep (1, 2) #v[2, 5] #v[1, 1, 1, 1] normals =
    some (#v[3/2, 63/16], #v[6], #v[-4, 2, 25, -2]) := by decide +kernel

example : (3/2 : ℚ) + 2 * (63/16) = 12 - (1/8) * 21 ∧ (12 : ℚ) - (1/8) * 21 = 75/8 := by norm_num

end CFDLean.Verification.ContractsGeometry
