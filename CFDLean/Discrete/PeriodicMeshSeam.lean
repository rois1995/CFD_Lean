import CFDLean.Discrete.FixedMeshReconstructionSeam
import CFDLean.Discrete.PeriodicMesh2D

/-! Lifted stencils for the accepted periodic mesh, with offsets tied to incident cells. -/
noncomputable section
namespace CFDLean.PeriodicMesh2D

open FixedMesh.Reconstruction

variable {N : ℕ}

def sampleLabels (k : Cell N) : Cell N × Cell N := (neighbor 0 k, neighbor 1 k)

def displacements (s : ℝ) (_k : Cell N) : Vector 2 × Vector 2 :=
  (![spacing N, 0], ![s * spacing N, spacing N])

def seamPeriod (s : ℝ) (f : Face N) : Vector 2 :=
  if f.1 = 0 then
    if f.2.2.val = N - 1 then ![1, 0] else 0
  else
    if f.2.1.val = N - 1 then ![s, 1] else 0

def liftedHead (s : ℝ) (f : Face N) : Vector 2 :=
  centroid s (neighbor f.1 f.2) + seamPeriod s f

def faceDisplacement (s : ℝ) (f : Face N) : Vector 2 :=
  if f.1 = 0 then (displacements s f.2).1 else (displacements s f.2).2

def faceOffsets (s : ℝ) (f : Face N) : Vector 2 × Vector 2 :=
  let v := faceDisplacement s f
  ((1 / 2 : ℝ) • v, -(1 / 2 : ℝ) • v)

def Nonwrapping (k : Cell N) : Prop := k.2.val ≤ N - 2 ∧ k.1.val ≤ N - 2

def OffSeam (f : Face N) : Prop :=
  if f.1 = 0 then f.2.2.val ≤ N - 2 else f.2.1.val ≤ N - 2

def ChartLocal (f : Face N) : Prop :=
  OffSeam f ∧ Nonwrapping f.2 ∧ Nonwrapping (neighbor f.1 f.2)

private theorem seamPeriod_zero (h : 2 ≤ N) (s : ℝ) (f : Face N) (hf : OffSeam f) :
    seamPeriod s f = 0 := by
  obtain ⟨a, k⟩ := f
  fin_cases a
  · have hi : k.2.val ≤ N - 2 := by simpa [OffSeam] using hf
    simp [seamPeriod, show k.2.val ≠ N - 1 by omega]
  · have hj : k.1.val ≤ N - 2 := by simpa [OffSeam] using hf
    simp [seamPeriod, show k.1.val ≠ N - 1 by omega]

private theorem next_center_coordinate (h : 2 ≤ N) (i : Fin N) :
    (((i.val + 1) % N : ℕ) + (1/2 : ℝ)) * spacing N +
        (if i.val = N - 1 then 1 else 0) =
      ((i.val : ℝ) + 1/2) * spacing N + spacing N := by
  have hi := i.isLt
  by_cases wrap : i.val = N - 1
  · have step : i.val + 1 = N := by omega
    have cast : (i.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast step
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have period : (N : ℝ) * spacing N = 1 := by simp [spacing, hn]
    rw [ite_eq_left wrap, step, Nat.mod_self, Nat.cast_zero]
    linear_combination -period - (spacing N) * cast
  · have step : i.val + 1 < N := by omega
    rw [ite_eq_right wrap, Nat.mod_eq_of_lt step, Nat.cast_add, Nat.cast_one]
    ring

theorem liftedHead_sub_centroid (h : 2 ≤ N) (s : ℝ) (f : Face N) :
    liftedHead s f - centroid s f.2 = faceDisplacement s f := by
  obtain ⟨a, k⟩ := f
  have hj : (neighbor a k).1.val = if a = 0 then k.1.val else (k.1.val + 1) % N :=
    (index_records h a k).2.2.2.1
  have hi : (neighbor a k).2.val = if a = 0 then (k.2.val + 1) % N else k.2.val :=
    (index_records h a k).2.2.2.2
  fin_cases a <;> simp at hi hj
  · have advance := next_center_coordinate h k.2
    by_cases wrap : k.2.val = N - 1 <;>
      funext j <;> fin_cases j <;>
      simp [liftedHead, seamPeriod, faceDisplacement, displacements, centroid, shear, hi, hj, wrap]
    all_goals
      simp [wrap] at advance
      linarith
  · have advance := next_center_coordinate h k.1
    by_cases wrap : k.1.val = N - 1 <;>
      funext j <;> fin_cases j <;>
      simp [liftedHead, seamPeriod, faceDisplacement, displacements, centroid, shear, hi, hj, wrap]
    all_goals
      simp [wrap] at advance
      first | linarith | linear_combination s * advance

theorem displacement_det (h : 2 ≤ N) (s : ℝ) (k : Cell N) :
    det (displacements s k).1 (displacements s k).2 = spacing N ^ 2 ∧ 0 < spacing N ^ 2 := by
  have hn : 0 < N := by omega
  constructor
  · simp [displacements, det, pow_two]
  · unfold spacing
    positivity

theorem facePoint_offsets (h : 2 ≤ N) (s : ℝ) (f : Face N) :
    centroid s f.2 + (faceOffsets s f).1 = facePoint s f ∧
      liftedHead s f + (faceOffsets s f).2 = facePoint s f := by
  have tail : centroid s f.2 + (faceOffsets s f).1 = facePoint s f := by
    obtain ⟨a, k⟩ := f
    fin_cases a <;> funext j <;> fin_cases j <;>
      simp [centroid, faceOffsets, faceDisplacement, displacements, facePoint, shear] <;> ring
  refine ⟨tail, ?_⟩
  rw [← tail, sub_eq_iff_eq_add.mp (liftedHead_sub_centroid h s f)]
  rw [add_comm (faceDisplacement s f), add_assoc]
  congr 1
  change faceDisplacement s f + (-(1 / 2 : ℝ)) • faceDisplacement s f =
    (1 / 2 : ℝ) • faceDisplacement s f
  module

theorem chart_displacements (h : 2 ≤ N) (s : ℝ) (k : Cell N) (hk : Nonwrapping k) :
    displacements s k =
      (centroid s (sampleLabels k).1 - centroid s k,
       centroid s (sampleLabels k).2 - centroid s k) := by
  have east : OffSeam ((0, k) : Face N) := by simpa [OffSeam] using hk.1
  have north : OffSeam ((1, k) : Face N) := by simpa [OffSeam] using hk.2
  exact Prod.ext
    (by simpa [sampleLabels, liftedHead, faceDisplacement, seamPeriod_zero h s _ east]
          using (liftedHead_sub_centroid h s (0, k)).symm)
    (by simpa [sampleLabels, liftedHead, faceDisplacement, seamPeriod_zero h s _ north]
          using (liftedHead_sub_centroid h s (1, k)).symm)

theorem chart_faceOffsets (h : 2 ≤ N) (s : ℝ) (f : Face N) (hf : ChartLocal f) :
    faceOffsets s f =
      (facePoint s f - centroid s f.2, facePoint s f - centroid s (neighbor f.1 f.2)) := by
  have hp := facePoint_offsets h s f
  exact Prod.ext
    (eq_sub_iff_add_eq.mpr (by simpa [add_comm] using hp.1))
    (eq_sub_iff_add_eq.mpr (by
      simpa [liftedHead, seamPeriod_zero h s f hf.1, add_comm] using hp.2))

theorem gradientAt_affine_chart (h : 2 ≤ N) (s A : ℝ) (β : Vector 2) (k : Cell N)
    (hk : Nonwrapping k) (valid : det (displacements s k).1 (displacements s k).2 ≠ 0) :
    gradientAt sampleLabels (displacements s) (fun i => A + dot β (centroid s i)) k valid = β := by
  have hd := chart_displacements h s k hk
  have hc : ValidStencil (centroid s) k (sampleLabels k) := by
    rw [ValidStencil, determinant_eq_det]
    simpa only [hd] using valid
  have eq := (gradient_eq_gradientOf (centroid s) (fun i => A + dot β (centroid s i))
    k (sampleLabels k) hc).symm.trans (gradient_affine (centroid s) A β k (sampleLabels k) hc)
  simpa only [gradientAt, gradientOf, hd] using eq

theorem displacement_det_ne (h : 2 ≤ N) (s : ℝ) (k : Cell N) :
    det (displacements s k).1 (displacements s k).2 ≠ 0 :=
  (displacement_det h s k).1.symm ▸ ne_of_gt (displacement_det h s k).2

theorem affine_chart_traces (h : 2 ≤ N) (s A : ℝ) (β : Vector 2) (f : Face N)
    (hf : ChartLocal f) :
    let u := fun i => A + dot β (centroid s i)
    let g := fun i => gradientAt sampleLabels (displacements s) u i (displacement_det_ne h s i)
    interiorTracesAt (interfaces h) u g f (faceOffsets s f) =
      (A + dot β (facePoint s f), A + dot β (facePoint s f)) := by
  dsimp only
  rw [chart_faceOffsets h s f hf]
  simp only [interiorTracesAt, interfaces]
  rw [gradientAt_affine_chart h s A β f.2 hf.2.1 (displacement_det_ne h s _),
      gradientAt_affine_chart h s A β (neighbor f.1 f.2) hf.2.2 (displacement_det_ne h s _)]
  apply Prod.ext <;> simp only [evaluateAt, dot, Fin.sum_univ_two, Pi.sub_apply] <;> ring

end CFDLean.PeriodicMesh2D
