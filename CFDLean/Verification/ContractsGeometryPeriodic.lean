import CFDLean.Exec.FV.Contracts.Periodic2DBalance
import CFDLean.Exec.E1.ExactStep

namespace CFDLean.Verification.ContractsGeometryPeriodic

open CFDLean.Exec CFDLean.Exec.FV
open scoped CFDLean.Exec.E1

private def grid := (Mesh2D.Periodic.generate (N := 2) (by decide) (fun n => (n : ℚ)) (1/2)).mesh
private def topology := Periodic2D.generatedTopology 2 (fun n => (n : ℚ)) (1/2)
private def seam := Mesh2D.Periodic.generateSeam (N := 2) (by decide) (fun n => (n : ℚ)) (1/2)
private def means : Mesh2D.Values ℚ 4 := #v[1, 2, -1, 3]
private def next (model : Model ℚ (Mesh2D.Area ℚ) ℚ) (flux : NumericalTransfer (Mesh2D.Area ℚ) ℚ) :=
  Periodic2D.step grid topology seam model (Reconstruction2D.reconstruct grid topology seam .first 1)
    flux 1 (1/16) means

example : next (Periodic2D.advectionModel (1,1)) (upwind (Mesh2D.PeriodicMUSCL.dotPair (1,1))) =
    #v[13/16, 33/16, -1/2, 21/8] := by decide +kernel

example : next Periodic2D.burgersModel Periodic2D.burgersTransfer = #v[7/8, 9/4, 0, 15/8] := by decide +kernel

example : grid.volume = #v[1/4, 1/4, 1/4, 1/4] := by decide +kernel

-- At N=1 every face would have identical owner and neighbour, excluded by Mesh2D.Interior.distinct.
private def faceAreas : Mesh2D.Values (Mesh2D.Area ℚ) 8 := Vector.ofFn fun f => grid.interior[f].area

example : faceAreas = #v[(1/2, -1/4), (1/2, -1/4), (1/2, -1/4), (1/2, -1/4),
    (0, 1/2), (0, 1/2), (0, 1/2), (0, 1/2)] := by decide +kernel
example : Mesh2D.scatter grid faceAreas (Vector.ofFn Fin.elim0) = #v[(0, 0), (0, 0), (0, 0), (0, 0)] := by
  decide +kernel

private def amount (u : Mesh2D.Values ℚ 4) := Fin.foldl 4 (fun sum i => sum + grid.volume[i] * u[i]) 0

example : amount means = 5/4 := by decide +kernel
example : amount (next (Periodic2D.advectionModel (1,1)) (upwind (Mesh2D.PeriodicMUSCL.dotPair (1,1)))) = 5/4 := by
  decide +kernel
example : amount (next Periodic2D.burgersModel Periodic2D.burgersTransfer) = 5/4 := by decide +kernel

end CFDLean.Verification.ContractsGeometryPeriodic
