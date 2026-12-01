import CFDLean.Exec.PeriodicMeshSeam

/-! Exact oracle replays through the periodic seam reconstruction and indexed generator. -/
noncomputable section
namespace ReviewCases.PeriodicMeshSeam

open CFDLean CFDLean.PeriodicMesh2D CFDLean.FixedMesh.Reconstruction CFDLean.Exec.Mesh2D

private theorem sizeTwo : 2 ≤ 2 := le_rfl
private def corner : Cell 2 := (1, 1)
private def east : Face 2 := (0, corner)
private def north : Face 2 := (1, corner)
private def s : ℝ := 1/2
private def G := CFDLean.PeriodicMesh2D.geometry sizeTwo s
private def a := Periodic.generateSeam sizeTwo (fun n => (n : ℝ)) s

theorem indexed_labels : a.samples[3] = (2, 1) := by decide

theorem indexed_rows :
    (areaVector a.displacements[3].1, areaVector a.displacements[3].2) =
      (![1/2, 0], ![1/4, 1/2]) := by
  have h := (Periodic.seam_refines sizeTwo s).2.1 corner
  change (areaVector a.displacements[3].1, areaVector a.displacements[3].2) =
    displacements s corner at h
  rw [h]
  apply Prod.ext <;> funext j <;> fin_cases j <;> norm_num [displacements, s, spacing]

theorem indexed_offsets :
    (areaVector a.offsets[3].1, areaVector a.offsets[3].2) =
       (![1/4, 0], ![-1/4, 0]) ∧
    (areaVector a.offsets[7].1, areaVector a.offsets[7].2) =
       (![1/8, 1/4], ![-1/8, -1/4]) := by
  constructor
  · have h := (Periodic.seam_refines sizeTwo s).2.2 east
    change (areaVector a.offsets[3].1, areaVector a.offsets[3].2) = faceOffsets s east at h
    rw [h]
    apply Prod.ext <;> funext j <;> fin_cases j <;>
      norm_num [faceOffsets, faceDisplacement, displacements, east, s, spacing]
  · have h := (Periodic.seam_refines sizeTwo s).2.2 north
    change (areaVector a.offsets[7].1, areaVector a.offsets[7].2) = faceOffsets s north at h
    rw [h]
    apply Prod.ext <;> funext j <;> fin_cases j <;>
      norm_num [faceOffsets, faceDisplacement, displacements, north, s, spacing]

theorem determinant_at_corner : det (displacements s corner).1 (displacements s corner).2 = 1/4 := by
  rw [(displacement_det sizeTwo s corner).1]
  norm_num [spacing]

theorem translated_edges :
    vertices s (neighbor 0 corner) 0 + seamPeriod s east = vertices s corner 1 ∧
    vertices s (neighbor 0 corner) 3 + seamPeriod s east = vertices s corner 2 ∧
    vertices s (neighbor 1 corner) 1 + seamPeriod s north = vertices s corner 2 ∧
    vertices s (neighbor 1 corner) 0 + seamPeriod s north = vertices s corner 3 := by
  have he : neighbor 0 ((1, 1) : Cell 2) = (1, 0) := rfl
  have hn : neighbor 1 ((1, 1) : Cell 2) = (0, 1) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    funext j <;> fin_cases j <;>
    norm_num [vertices, vertex, shear, spacing, seamPeriod, corner, east, north, s, he, hn]

private def u (k : Cell 2) : ℝ := (![1, 3, 2, 7] : Fin 4 → ℝ) (cellIndex 2 k)
private def g (field : Cell 2 → ℝ) (k : Cell 2) : Vector 2 :=
  gradientAt sampleLabels (displacements s) field k (displacement_det_ne sizeTwo s k)

private def expectedG (k : Cell 2) : Vector 2 :=
  (![![4, 0], ![-4, 10], ![10, -7], ![-10, -3]] : Fin 4 → Vector 2) (cellIndex 2 k)

private theorem gradients_exact : g u = expectedG := by
  have rot0 : finRotate 2 0 = 1 := rfl
  have rot1 : finRotate 2 1 = 0 := rfl
  funext k
  obtain ⟨j, i⟩ := k
  fin_cases j <;> fin_cases i <;> funext coord <;> fin_cases coord <;>
    norm_num [g, gradientAt, gradientOf, det, displacements, spacing, sampleLabels, neighbor,
      rot0, rot1, u, expectedG, cellIndex, finProdFinEquiv, s]

private theorem east_head : G.interfaces.head east = (1, 0) := rfl
private theorem north_head : G.interfaces.head north = (0, 1) := rfl

theorem east_trace : interiorTracesAt G.interfaces u (g u) east (faceOffsets s east) = (9/2, -1/2) := by
  rw [gradients_exact]
  simp only [interiorTracesAt, east_head]
  change (evaluateAt (u corner) (expectedG corner) (faceOffsets s east).1,
      evaluateAt (u (1, 0)) (expectedG (1, 0)) (faceOffsets s east).2) = _
  norm_num [evaluateAt, dot, Fin.sum_univ_two, u, expectedG, cellIndex, finProdFinEquiv, faceOffsets,
    faceDisplacement, displacements, spacing, east, corner, s]

theorem north_trace : interiorTracesAt G.interfaces u (g u) north (faceOffsets s north) = (5, 1) := by
  rw [gradients_exact]
  simp only [interiorTracesAt, north_head]
  change (evaluateAt (u corner) (expectedG corner) (faceOffsets s north).1,
      evaluateAt (u (0, 1)) (expectedG (0, 1)) (faceOffsets s north).2) = _
  norm_num [evaluateAt, dot, Fin.sum_univ_two, u, expectedG, cellIndex, finProdFinEquiv, faceOffsets,
    faceDisplacement, displacements, spacing, north, corner, s]

theorem wrong_north_offsets :
    let o := (faceOffsets s north).1
    interiorTracesAt G.interfaces u (g u) north (o, o) = (5, 5) ∧
    interiorTracesAt G.interfaces u (g u) north
      (o, facePoint s north - centroid s (G.interfaces.head north)) = (5, 9) := by
  dsimp only
  rw [gradients_exact]
  simp only [interiorTracesAt, north_head]
  change ((evaluateAt (u corner) (expectedG corner) (faceOffsets s north).1, _) = _) ∧
    ((evaluateAt (u corner) (expectedG corner) (faceOffsets s north).1, _) = _)
  norm_num [evaluateAt, dot, Fin.sum_univ_two, u, expectedG, cellIndex, finProdFinEquiv,
    faceOffsets, faceDisplacement, displacements, facePoint, centroid, shear, spacing, north, corner, s]

theorem unlifted_displacements :
    centroid s (G.interfaces.head east) - centroid s corner = ![-1/2, 0] ∧
    centroid s (G.interfaces.head north) - centroid s corner = ![-1/4, -1/2] := by
  rw [east_head, north_head]
  constructor <;> funext j <;> fin_cases j <;> norm_num [centroid, shear, spacing, corner, s]

theorem constant_and_zero (f : Face 2) :
    interiorTracesAt G.interfaces (fun _ => 9) (g (fun _ => 9)) f (faceOffsets s f) = (9, 9) ∧
    interiorTracesAt G.interfaces u (fun _ => 0) f (faceOffsets s f) =
      (u (G.interfaces.tail f), u (G.interfaces.head f)) := by
  exact ⟨interiorTracesAt_constant _ sampleLabels (displacements s) _ _ _ _
      (displacement_det_ne sizeTwo s _) (displacement_det_ne sizeTwo s _) rfl rfl,
    interiorTracesAt_zero _ _ _ _ _ rfl rfl⟩

theorem reversal :
    let reversed := { G with interfaces := G.interfaces.reverse (fun _ => True),
                             interiorArea := fun f => -G.interiorArea f }
    interiorTracesAt reversed.interfaces u (g u) north (faceOffsets s north).swap = (1, 5) := by
  dsimp only
  rw [interiorTracesAt_reverse G (fun _ => True) u (g u) north _ trivial, north_trace]
  rfl

private def c : Cell 2 ≃ Cell 2 := (cellIndex 2).trans ((finRotate 4).trans (cellIndex 2).symm)
private def e : Face 2 ≃ Face 2 := (faceIndex 2).trans (((finRotate 8) ^ 3).trans (faceIndex 2).symm)

theorem relabeled_east_trace :
    let d := displacements s ∘ c.symm
    let movedG := fun k => gradientAt (reindexStencil sampleLabels c) d (u ∘ c.symm) k
      (by simpa [d] using displacement_det_ne sizeTwo s (c.symm k))
    interiorTracesAt (G.reindex c e (Equiv.refl _)).interfaces (u ∘ c.symm) movedG (e east)
      ((faceOffsets s ∘ e.symm) (e east)) = (9/2, -1/2) := by
  dsimp only
  have hmove :
      (fun k => gradientAt (reindexStencil sampleLabels c) (displacements s ∘ c.symm)
        (u ∘ c.symm) k (by simpa using displacement_det_ne sizeTwo s (c.symm k))) = g u ∘ c.symm := by
    funext k
    obtain ⟨j, rfl⟩ := c.surjective k
    exact (gradientAt_reindex sampleLabels (displacements s) u c j
      (displacement_det_ne sizeTwo s j)).trans (congrArg (g u) (c.symm_apply_apply j)).symm
  rw [hmove, interiorTracesAt_reindex, east_trace]

theorem affine_chart :
    let face : Face 3 := (0, (0, 0))
    let u3 := fun k => 4 + dot ![2, -3] (centroid s k)
    let g3 := fun k => gradientAt sampleLabels (displacements s) u3 k
      (displacement_det_ne (N := 3) (by decide) s k)
    interiorTracesAt (interfaces (by decide : 2 ≤ 3)) u3 g3 face (faceOffsets s face) = (13/3, 13/3) := by
  dsimp only
  have localFace : ChartLocal ((0, (0, 0)) : Face 3) := by
    unfold ChartLocal OffSeam Nonwrapping
    decide
  rw [affine_chart_traces (by decide : 2 ≤ 3) s 4 ![2, -3] (0, (0, 0)) localFace]
  norm_num [dot, Fin.sum_univ_two, facePoint, shear, spacing, s]

end ReviewCases.PeriodicMeshSeam
