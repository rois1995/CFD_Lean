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

example : (1 + 2 - 1 + 3 : ℚ) / 4 = 5/4 ∧
    (13/16 + 33/16 - 1/2 + 21/8 : ℚ) / 4 = 5/4 ∧ (7/8 + 9/4 + 0 + 15/8 : ℚ) / 4 = 5/4 := by norm_num

end CFDLean.Verification.ContractsGeometryPeriodic
