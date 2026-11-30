import CFDLean.Discrete.FixedMeshReconstruction
import ReviewCases.ScalarAdvection

/-! Frozen rational oracles through the production scalar trace functions. -/
noncomputable section
namespace ReviewCases.FixedMeshReconstruction
open CFDLean CFDLean.FixedMesh.Reconstruction

private def G := ScalarAdvection.Patch.geometry

private def points : Points (Fin 4) (Fin 4) (Fin 4 × Bool) where
  centroid := ![![1/2, 1/2], ![3/2, 1/2], ![1/2, 3/2], ![3/2, 3/2]]
  interior := ![![1, 1/2], ![1, 3/2], ![1/2, 1], ![3/2, 1]]
  boundary b :=
    if b.2 then ![(![1/2, 3/2, 1/2, 3/2] : Vector 4) b.1, (![0, 0, 2, 2] : Vector 4) b.1]
    else ![(![0, 2, 0, 2] : Vector 4) b.1, (![1/2, 1/2, 3/2, 3/2] : Vector 4) b.1]

private def samples : Fin 4 → Fin 4 × Fin 4 := ![(1, 3), (3, 0), (0, 3), (0, 2)]
private def east : Fin 4 × Bool := (1, false)

private theorem tail (f : Fin 4) : G.interfaces.tail f = ![0, 2, 0, 1] f := by
  fin_cases f <;> rfl

private theorem head (f : Fin 4) : G.interfaces.head f = ![1, 3, 2, 3] f := by
  fin_cases f <;> rfl

private theorem east_owner : G.interfaces.owner east = 1 := rfl

theorem determinant_values (i : Fin 4) :
    determinant points.centroid i (samples i) = ![1, 1, 1, -1] i := by
  fin_cases i <;> norm_num [determinant, points, samples]

private theorem valid (i : Fin 4) : ValidStencil points.centroid i (samples i) := by
  rw [ValidStencil, determinant_values]
  fin_cases i <;> norm_num

theorem singular_stencil : ¬ ValidStencil points.centroid 0 (1, 1) := by
  norm_num [ValidStencil, determinant, points]

private def recovered (u : Fin 4 → ℝ) (i : Fin 4) : Vector 2 :=
  gradient points.centroid u i (samples i) (valid i)

theorem constants :
    (∀ i, recovered (fun _ => 9) i = 0) ∧
    (∀ f, interiorTraces points G.interfaces (fun _ => 9) (recovered (fun _ => 9)) f = (9, 9)) ∧
    boundaryTrace points G.interfaces (fun _ => 9) (recovered (fun _ => 9)) east = 9 := by
  have h := constant_traces points G.interfaces 9 samples valid
  exact ⟨fun i => gradient_constant _ _ _ _ (valid i), h.1, h.2 east⟩

private def affineData : Fin 4 → ℝ := ![5, 7, 2, 4]
private def affineValues : Fin 4 → ℝ := ![6, 3, 7/2, 11/2]

private theorem affine_samples :
    affineData = fun i => 11/2 + dot (![2, -3] : Vector 2) (points.centroid i) := by
  funext i
  fin_cases i <;> norm_num [affineData, points, dot, Fin.sum_univ_two]

theorem affine_gradients (i : Fin 4) : recovered affineData i = ![2, -3] := by
  rw [affine_samples]
  exact gradient_affine _ _ _ _ _ (valid i)

theorem affine_interior (f : Fin 4) :
    interiorTraces points G.interfaces affineData (recovered affineData) f =
      (affineValues f, affineValues f) := by
  rw [affine_samples]
  unfold recovered
  rw [(affine_traces points G.interfaces (11/2) ![2, -3] samples valid).1 f]
  fin_cases f <;> norm_num [points, affineValues, dot, Fin.sum_univ_two]

theorem affine_east : boundaryTrace points G.interfaces affineData (recovered affineData) east = 8 := by
  rw [affine_samples]
  unfold recovered
  rw [(affine_traces points G.interfaces (11/2) ![2, -3] samples valid).2 east]
  norm_num [points, east, dot, Fin.sum_univ_two]

private def localSamples (i : Fin 4) : Fin 4 × Fin 4 :=
  if i = 2 then (0, 0) else samples i

private def localGradient (i : Fin 4) : Vector 2 :=
  if i = 2 then 0 else ![2, -3]

/-- Face 0 and the east boundary reproduce affine values even though cell 2 has a singular stencil. -/
theorem affine_local_stencils :
    (¬ ValidStencil points.centroid 2 (localSamples 2)) ∧
    interiorTraces points G.interfaces affineData localGradient 0 = (6, 6) ∧
    boundaryTrace points G.interfaces affineData localGradient east = 8 := by
  have h0 : ValidStencil points.centroid 0 (localSamples 0) := by
    simpa [localSamples] using valid 0
  have h1 : ValidStencil points.centroid 1 (localSamples 1) := by
    simpa [localSamples] using valid 1
  have hgradient (i : Fin 4) (hi : i ≠ 2) (h : ValidStencil points.centroid i (localSamples i)) :
      localGradient i =
        gradient points.centroid (fun j => 11/2 + dot (![2, -3] : Vector 2) (points.centroid j))
          i (localSamples i) h := by
    rw [localGradient, ite_eq_right hi, gradient_affine]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [ValidStencil, determinant, localSamples]
    ring
  · rw [affine_samples, affine_interiorTrace points G.interfaces (11/2) ![2, -3]
      localSamples localGradient 0 h0 h1 (hgradient 0 (by decide) h0) (hgradient 1 (by decide) h1)]
    norm_num [points, dot, Fin.sum_univ_two]
  · rw [affine_samples, affine_boundaryTrace points G.interfaces (11/2) ![2, -3]
      localSamples localGradient east h1 (hgradient 1 (by decide) h1)]
    norm_num [points, east, dot, Fin.sum_univ_two]

private def nonAffine : Fin 4 → ℝ := ![1, 3, 2, 7]
private def expectedGradients : Fin 4 → Vector 2 := ![![2, 4], ![2, 4], ![5, 1], ![5, 1]]

theorem nonAffine_gradients (i : Fin 4) : recovered nonAffine i = expectedGradients i := by
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [recovered, gradient, determinant, points, samples, nonAffine, expectedGradients]

private def expectedTraces : Fin 4 → ℝ × ℝ := ![(2, 2), (9/2, 9/2), (3, 3/2), (5, 13/2)]

theorem nonAffine_interior (f : Fin 4) :
    interiorTraces points G.interfaces nonAffine (recovered nonAffine) f = expectedTraces f := by
  rw [show recovered nonAffine = expectedGradients from funext nonAffine_gradients]
  fin_cases f <;> norm_num [interiorTraces, evaluate, points, tail, head, nonAffine, expectedGradients, expectedTraces, dot, Fin.sum_univ_two]

theorem nonAffine_east : boundaryTrace points G.interfaces nonAffine (recovered nonAffine) east = 4 := by
  rw [show recovered nonAffine = expectedGradients from funext nonAffine_gradients]
  simp only [boundaryTrace, east_owner]
  norm_num [evaluate, points, east, nonAffine, expectedGradients, dot, Fin.sum_univ_two]

theorem reversed_north :
    let G' := { G with interfaces := G.interfaces.reverse (· = 2),
                       interiorArea := fun j => if j = 2 then -G.interiorArea j else G.interiorArea j }
    interiorTraces points G'.interfaces nonAffine (recovered nonAffine) 2 = (3/2, 3) := by
  dsimp only
  rw [interiorTraces_reverse points G (· = 2) _ _ 2 rfl, nonAffine_interior]
  rfl

theorem zero_gradient_north :
    interiorTraces points G.interfaces nonAffine (fun _ => 0) 2 = (1, 2) := by
  rw [interiorTraces_zero _ _ _ _ _ rfl rfl]
  rfl

theorem wrong_north_offsets :
    (let eval := evaluate (fun _ : Fin 4 => 0) nonAffine (recovered nonAffine)
     (eval 0 (points.interior 2), eval 2 (points.interior 2))) = (6, 11/2) ∧
    (let eval := evaluate (fun _ : Fin 4 => points.centroid 0) nonAffine (recovered nonAffine)
     (eval 0 (points.interior 2), eval 2 (points.interior 2))) = (3, 5/2) := by
  rw [show recovered nonAffine = expectedGradients from funext nonAffine_gradients]
  norm_num [evaluate, points, nonAffine, expectedGradients, dot, Fin.sum_univ_two]

private def c := finRotate 4
private def e := (finRotate 4).symm
private def b : Equiv.Perm (Fin 4 × Bool) := Equiv.prodCongr Fin.revPerm Equiv.boolNot
private def moved := points.reindex c e b
private def movedMesh := G.reindex c e b

private theorem movedValid (j : Fin 4) : ValidStencil moved.centroid j (reindexStencil samples c j) := by
  obtain ⟨i, rfl⟩ := c.surjective j
  exact (validStencil_reindex points.centroid samples c i).mpr (valid i)

private def movedGradient (j : Fin 4) : Vector 2 :=
  gradient moved.centroid (nonAffine ∘ c.symm) j (reindexStencil samples c j) (movedValid j)

private theorem movedGradient_eq : movedGradient = recovered nonAffine ∘ c.symm := by
  funext j
  obtain ⟨i, rfl⟩ := c.surjective j
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  exact gradient_reindex points.centroid nonAffine samples c i (valid i)

theorem relabeled_interior (f : Fin 4) :
    interiorTraces moved movedMesh.interfaces (nonAffine ∘ c.symm) movedGradient f =
      (![(9/2, 9/2), (3, 3/2), (5, 13/2), (2, 2)] : Fin 4 → ℝ × ℝ) f := by
  rw [movedGradient_eq]
  have h := interiorTraces_reindex points G nonAffine (recovered nonAffine) c e b (e.symm f)
  simp only [Equiv.apply_symm_apply] at h
  change interiorTraces (points.reindex c e b) (G.reindex c e b).interfaces
    (nonAffine ∘ c.symm) (recovered nonAffine ∘ c.symm) f = _
  rw [h, nonAffine_interior]
  fin_cases f <;> rfl

theorem relabeled_east :
    boundaryTrace moved movedMesh.interfaces (nonAffine ∘ c.symm) movedGradient (2, true) = 4 := by
  rw [movedGradient_eq]
  change boundaryTrace (points.reindex c e b) (G.reindex c e b).interfaces
    (nonAffine ∘ c.symm) (recovered nonAffine ∘ c.symm) (b east) = 4
  rw [boundaryTrace_reindex, nonAffine_east]

end ReviewCases.FixedMeshReconstruction
