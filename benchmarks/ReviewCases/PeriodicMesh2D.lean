import CFDLean.Exec.PeriodicMesh2D

/-! Exact replays of the periodic mesh proposal using the production entry points. -/
namespace ReviewCases.PeriodicMesh2D

open CFDLean CFDLean.PeriodicMesh2D
open CFDLean.Exec.Mesh2D
open MeasureTheory

noncomputable section

private theorem size_two : 2 ≤ 2 := le_rfl
private def corner : Cell 2 := (1, 1)
private def sheared := Periodic.generate size_two (fun n => (n : ℝ)) (1/2)

theorem sheared_seam_ids :
    (cellIndex 2 corner).val = 3 ∧
    (faceIndex 2 (0, corner)).val = 3 ∧ (faceIndex 2 (1, corner)).val = 7 ∧
    sheared.mesh.interior[3].owner.val = 3 ∧ sheared.mesh.interior[3].neighbor.val = 2 ∧
    sheared.mesh.interior[7].owner.val = 3 ∧ sheared.mesh.interior[7].neighbor.val = 1 := by
  decide

theorem sheared_cell :
    areaVector sheared.centers[3] = ![9/8,3/4] ∧ sheared.mesh.volume[3] = 1/4 := by
  constructor
  · have hm := (Periodic.points_refine size_two (1/2)).1 corner
    refine hm.trans ?_
    funext i
    fin_cases i <;> norm_num [centroid, corner, spacing, shear]
  · have hm := (Periodic.geometry_refines size_two (1/2)).1 (cellIndex 2 corner)
    refine hm.trans ?_
    norm_num [FixedMesh.Geometry.reindex, CFDLean.PeriodicMesh2D.geometry, spacing]

theorem sheared_east :
    areaVector sheared.midpoints[3] = ![11/8,3/4] ∧
    areaVector sheared.mesh.interior[3].area = ![1/2,-1/4] := by
  constructor
  · have hm := (Periodic.points_refine size_two (1/2)).2.1 (0, corner)
    refine hm.trans ?_
    funext i
    fin_cases i <;> norm_num [facePoint, corner, spacing, shear]
  · have hm := ((Periodic.geometry_refines size_two (1/2)).2 (faceIndex 2 (0, corner))).2.2
    refine hm.trans ?_
    funext i
    fin_cases i <;> norm_num [FixedMesh.Geometry.reindex, CFDLean.PeriodicMesh2D.geometry, area, spacing]

theorem sheared_north :
    areaVector sheared.midpoints[7] = ![5/4,1] ∧
    areaVector sheared.mesh.interior[7].area = ![0,1/2] := by
  constructor
  · have hm := (Periodic.points_refine size_two (1/2)).2.1 (1, corner)
    refine hm.trans ?_
    funext i
    fin_cases i <;> norm_num [facePoint, corner, spacing, shear]
  · have hm := ((Periodic.geometry_refines size_two (1/2)).2 (faceIndex 2 (1, corner))).2.2
    refine hm.trans ?_
    funext i
    fin_cases i <;> norm_num [FixedMesh.Geometry.reindex, CFDLean.PeriodicMesh2D.geometry, area, spacing]

theorem sheared_scale : sheared.scaleSquared = 5/16 := by
  refine ((Periodic.points_refine size_two (1/2)).2.2 corner).trans ?_
  rw [meshScale_eq size_two, mul_pow,
    Real.sq_sqrt (by positivity)]
  norm_num [spacing]

theorem sheared_lift :
    (volume (cellSet (1/2 : ℝ) corner)).toReal = 1/4 ∧
    ((volume (cellSet (1/2 : ℝ) corner)).toReal)⁻¹ •
      (∫ x in cellSet (1/2 : ℝ) corner, x) = (![9/8,3/4] : CFDLean.Vector 2) := by
  refine ⟨?_, ?_⟩
  · rw [(volume_geometry size_two (1/2) corner).2.1]
    norm_num [CFDLean.PeriodicMesh2D.geometry, spacing]
  · rw [centroid_integral size_two]
    funext i
    fin_cases i <;> norm_num [centroid, corner, spacing, shear]

theorem sheared_closure (k : Cell 2) :
    let G := CFDLean.PeriodicMesh2D.geometry size_two (1/2)
    FixedMesh.residual G.interfaces G.interiorArea G.boundaryArea k = 0 :=
  closure size_two (1/2) k

theorem cartesian_seams :
    (neighbor (0 : Fin 2) ((2,2) : Cell 3)) = (2,0) ∧
    (neighbor (1 : Fin 2) ((2,2) : Cell 3)) = (0,2) ∧
    facePoint (0 : ℝ) (0, ((2,2) : Cell 3)) = ![1,5/6] ∧
    facePoint (0 : ℝ) (1, ((2,2) : Cell 3)) = ![5/6,1] := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  all_goals
    funext i
    fin_cases i <;> norm_num [facePoint, spacing, shear]

theorem unit_shear_north_seam :
    neighbor (1 : Fin 2) ((3,3) : Cell 4) = (0,3) ∧
    facePoint (1 : ℝ) (1, ((3,3) : Cell 4)) = ![15/8,1] := by
  refine ⟨rfl, ?_⟩
  funext i
  fin_cases i <;> norm_num [facePoint, spacing, shear]

theorem negative_shear_east_seam :
    neighbor (0 : Fin 2) ((3,3) : Cell 4) = (3,0) ∧
    facePoint (-1/2 : ℝ) (0, ((3,3) : Cell 4)) = ![9/16,7/8] ∧
    area 4 (-1/2) 0 = ![1/4,1/8] := by
  refine ⟨rfl, ?_, ?_⟩
  all_goals
    funext i
    fin_cases i <;> norm_num [facePoint, spacing, shear, area]

end
end ReviewCases.PeriodicMesh2D
