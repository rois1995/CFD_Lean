import CFDLean.Exec.UnifiedMUSCL
import CFDLean.Exec.WenoRefinement
import CFDLean.Exec.NonuniformTransfer

/-! Exact-real refinement of the additional FV1D-U Burgers SSP compositions. -/

noncomputable section
namespace CFDLean.Exec

open Periodic
open _root_.CFDLean.Exec.FV1D (samples axpby_samples)

variable {n : ℕ} [NeZero n]

/-- U-B1. The graded first-order SSPRK2 kernel stores the FVNA-F composition. -/
theorem burgersNonuniformSsprk2_refines (w : Array ℝ) (hw : w.size = n)
    (hp : ∀ (i : ℕ) (hi : i < w.size), 0 < w[i]) (dt : ℝ) (_hdt : 0 ≤ dt)
    (u : ZMod n → ℝ) (old : Array ℝ) (hu : old = samples u) :
    burgersNonuniformSsprk2 dt w old =
      samples (Time.SSP.ssprk2 (Burgers.Nonuniform.firstOrderStep (meshOf w hw hp) dt) u) := by
  have half : (Scalar.half : ℝ) = 1 / 2 := rfl
  simp only [burgersNonuniformSsprk2, half]
  rw [burgers_nonuniform_refines dt w hw hp u old hu,
    burgers_nonuniform_refines dt w hw hp _ _ rfl, hu, axpby_samples]
  rfl

/-- U-B1. The graded first-order SSPRK3 kernel stores the FVNA-F composition. -/
theorem burgersNonuniformSsprk3_refines (w : Array ℝ) (hw : w.size = n)
    (hp : ∀ (i : ℕ) (hi : i < w.size), 0 < w[i]) (dt : ℝ) (_hdt : 0 ≤ dt)
    (u : ZMod n → ℝ) (old : Array ℝ) (hu : old = samples u) :
    burgersNonuniformSsprk3 dt w old =
      samples (Time.SSP.ssprk3 (Burgers.Nonuniform.firstOrderStep (meshOf w hw hp) dt) u) := by
  have half : (Scalar.half : ℝ) = 1 / 2 := rfl
  simp only [burgersNonuniformSsprk3, half]
  rw [burgers_nonuniform_refines dt w hw hp u old hu,
    burgers_nonuniform_refines dt w hw hp _ _ rfl, hu, axpby_samples,
    burgers_nonuniform_refines dt w hw hp _ _ rfl, axpby_samples]
  rfl

omit [NeZero n] in
private theorem wenoStage_represents (w : Array ℝ) (hw : w.size = n)
    (hp : ∀ i : Fin w.size, 0 < w[i]) (ε : {x : ℝ // 0 < x}) (dt : ℝ)
    {u : Array ℝ} {v : Fin n → ℝ} (h : Represents u v) :
    let mesh : Mesh1D (Fin n) := ⟨arrayGrid n, fun j => widthAt w j.val,
      fun j => by rw [widthAt_of_lt _ (hw.symm ▸ j.isLt)]; exact hp ⟨j.val, hw.symm ▸ j.isLt⟩⟩
    Represents (burgersWenoStep ε.val dt w u) ((CFDLean.FV1D.Reconstruction.gradedWeno mesh ε).step
      (CFDLean.FV1D.face Burgers.physicalFlux Burgers.Rusanov.waveSpeed) dt v) := by
  obtain ⟨hs, hu⟩ := h
  subst hs
  have hf : v = fun i => u[i] := funext fun i => (hu i).symm
  subst v
  have size : (burgersWenoStep ε.val dt w u).size = u.size := Array.size_ofFn
  refine ⟨size, fun i => ?_⟩
  have hi : i.val < (burgersWenoStep ε.val dt w u).size := size.symm ▸ i.isLt
  simpa only [getElem?_pos (burgersWenoStep ε.val dt w u) i.val hi, Option.getD_some] using
    burgersWenoStep_refines ε dt w u hw hp i

omit [NeZero n] in
/-- U-B1. The graded WENO SSPRK2 kernel represents the B-F composition. -/
theorem burgersWenoSsprk2_refines (_hn : 0 < n) (w : Array ℝ) (hw : w.size = n)
    (hp : ∀ i : Fin w.size, 0 < w[i]) (ε : {x : ℝ // 0 < x}) (dt : ℝ) (_hdt : 0 ≤ dt)
    {u : Array ℝ} {v : Fin n → ℝ} (h : Represents u v) :
    let mesh : Mesh1D (Fin n) := ⟨arrayGrid n, fun j => widthAt w j.val,
      fun j => by rw [widthAt_of_lt _ (hw.symm ▸ j.isLt)]; exact hp ⟨j.val, hw.symm ▸ j.isLt⟩⟩
    Represents (burgersWenoSsprk2 ε.val dt w u) (Time.SSP.ssprk2
      ((CFDLean.FV1D.Reconstruction.gradedWeno mesh ε).step (CFDLean.FV1D.face Burgers.physicalFlux Burgers.Rusanov.waveSpeed) dt) v) :=
  axpby_refines _ _ h (wenoStage_represents w hw hp ε dt (wenoStage_represents w hw hp ε dt h))

open scoped BigOperators

/-- Scalar width-weighted total for arrays with one width per cell. -/
def burgersWeightedTotal (w u : Array ℝ) : ℝ := sumArray (Array.zipWith (· * ·) w u)

omit [NeZero n] in
private theorem burgersWeightedTotal_represents {w u : Array ℝ} {W U : Fin n → ℝ}
    (hw : Represents w W) (hu : Represents u U) :
    burgersWeightedTotal w u = ∑ i, W i * U i := by
  apply sumArray_eq
  refine ⟨by simp [hw.choose, hu.choose], fun i => ?_⟩
  rw [Array.getElem_zipWith, hw.choose_spec, hu.choose_spec]

private theorem burgersWeightedTotal_blend {w u v : Array ℝ} (hu : u.size = w.size)
    (hv : v.size = w.size) (a b : ℝ) :
    burgersWeightedTotal w (axpby a u b v) =
      a * burgersWeightedTotal w u + b * burgersWeightedTotal w v := by
  let W (i : Fin w.size) := w[i]
  let U (i : Fin w.size) := u[i.val]'(by rw [hu]; exact i.isLt)
  let V (i : Fin w.size) := v[i.val]'(by rw [hv]; exact i.isLt)
  have hw : Represents w W := represents_self w
  have hU : Represents u U := ⟨hu, fun _ => rfl⟩
  have hV : Represents v V := ⟨hv, fun _ => rfl⟩
  rw [burgersWeightedTotal_represents hw (axpby_refines a b hU hV),
    burgersWeightedTotal_represents hw hU, burgersWeightedTotal_represents hw hV]
  calc
    _ = ∑ i, (a * (W i * U i) + b * (W i * V i)) := by
      apply Finset.sum_congr rfl
      intro i _
      change W i * (a * U i + b * V i) = _
      ring
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

private theorem wenoStep_weightedTotal (w : Array ℝ) (hp : ∀ i : Fin w.size, 0 < w[i])
    (ε : {x : ℝ // 0 < x}) (dt : ℝ) (u : Array ℝ) (hu : u.size = w.size) :
    burgersWeightedTotal w (burgersWenoStep ε.val dt w u) = burgersWeightedTotal w u := by
  let U (i : Fin w.size) := u[i.val]'(by rw [hu]; exact i.isLt)
  have hU : Represents u U := ⟨hu, fun _ => rfl⟩
  have hw := represents_self w
  rw [burgersWeightedTotal_represents hw (wenoStage_represents w rfl hp ε dt hU),
    burgersWeightedTotal_represents hw hU]
  let mesh : Mesh1D (Fin w.size) := ⟨arrayGrid w.size, fun i => widthAt w i.val,
    fun i => by rw [widthAt_of_lt w i.isLt]; exact hp i⟩
  let R := CFDLean.FV1D.Reconstruction.gradedWeno mesh ε
  let face := CFDLean.FV1D.face Burgers.physicalFlux Burgers.Rusanov.waveSpeed
  have he := CFDLean.FV1D.Reconstruction.step_weighted_sum R face dt U
  change (∑ i, widthAt w i.val • R.step face dt U i) = ∑ i, widthAt w i.val • U i at he
  have hwidth (i : Fin w.size) : widthAt w i.val = w[i] := widthAt_of_lt w i.isLt
  simpa only [smul_eq_mul, hwidth] using he

private theorem firstStep_weightedTotal (w : Array ℝ) (hn : 0 < w.size)
    (hp : ∀ i : Fin w.size, 0 < w[i]) (dt : ℝ) (u : Array ℝ) (hu : u.size = w.size) :
    burgersWeightedTotal w (FV1D.nonuniformStepArray FV1D.burgers Scalar.half dt w u) =
      burgersWeightedTotal w u := by
  let _ : NeZero w.size := ⟨Nat.ne_of_gt hn⟩
  exact burgers_nonuniformStepArray_weighted_sum w rfl (fun i hi => hp ⟨i, hi⟩) dt u hu

private theorem stages2_invariant (E : Array ℝ → Array ℝ) (P : Array ℝ → Prop)
    (hE : ∀ u, P u → P (E u))
    (hblend : ∀ a b : ℝ, a + b = 1 → ∀ u v, P u → P v → P (axpby a u b v))
    (u : Array ℝ) (hu : P u) :
    ∀ v ∈ [E u, E (E u), axpby (1/2) u (1/2) (E (E u))], P v := by
  have h1 := hE u hu
  have h2 := hE _ h1
  have ho := hblend (1/2) (1/2) (by norm_num) u _ hu h2
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl)
  · exact h1
  · exact h2
  · exact ho

private theorem stages3_invariant (E : Array ℝ → Array ℝ) (P : Array ℝ → Prop)
    (hE : ∀ u, P u → P (E u))
    (hblend : ∀ a b : ℝ, a + b = 1 → ∀ u v, P u → P v → P (axpby a u b v))
    (u : Array ℝ) (hu : P u) :
    let y₂ := axpby (3/4) u (1/4) (E (E u))
    ∀ v ∈ [E u, E (E u), y₂, E y₂, axpby (1/3) u (2/3) (E y₂)], P v := by
  have h1 := hE u hu
  have h2 := hE _ h1
  have hy := hblend (3/4) (1/4) (by norm_num) u _ hu h2
  have hz := hE _ hy
  have ho := hblend (1/3) (2/3) (by norm_num) u _ hu hz
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl)
  · exact h1
  · exact h2
  · exact hy
  · exact hz
  · exact ho

private def HasTotal (w : Array ℝ) (t : ℝ) (u : Array ℝ) : Prop :=
  u.size = w.size ∧ burgersWeightedTotal w u = t

private theorem total_invariant_blend (w : Array ℝ) (t a b : ℝ) (hab : a + b = 1)
    (u v : Array ℝ) (hu : HasTotal w t u) (hv : HasTotal w t v) :
    HasTotal w t (axpby a u b v) := by
  refine ⟨by simp [axpby, hu.1, hv.1], ?_⟩
  rw [burgersWeightedTotal_blend hu.1 hv.1, hu.2, hv.2, ← add_mul, hab, one_mul]

private theorem size_and_total (E : Array ℝ → Array ℝ) (w : Array ℝ) (t : ℝ)
    (hs : ∀ u, (E u).size = u.size)
    (ht : ∀ u, u.size = w.size → burgersWeightedTotal w (E u) = burgersWeightedTotal w u)
    (u : Array ℝ) (hu : HasTotal w t u) : HasTotal w t (E u) :=
  ⟨(hs u).trans hu.1, (ht u hu.1).trans hu.2⟩

omit [NeZero n] in
/-- U-B2. Both graded first-order RK2 FE outputs and the final blend conserve the total. -/
theorem burgersNonuniformSsprk2Stages_weightedTotal (w u : Array ℝ) (hw : w.size = u.size)
    (hn : 0 < u.size) (hp : ∀ i : Fin w.size, 0 < w[i]) (dt : ℝ) (_hdt : 0 ≤ dt) :
    let E := FV1D.nonuniformStepArray FV1D.burgers Scalar.half dt w
    ∀ v ∈ [E u, E (E u), burgersNonuniformSsprk2 dt w u],
      burgersWeightedTotal w v = burgersWeightedTotal w u := by
  intro E v hv
  exact (stages2_invariant E _ (size_and_total E w _
    (fun _ => Array.size_ofFn) (firstStep_weightedTotal w (hw.symm ▸ hn) hp dt))
    (total_invariant_blend w _) u ⟨hw.symm, rfl⟩ v hv).2

omit [NeZero n] in
/-- U-B2. Every graded first-order RK3 FE output and blend conserves the total. -/
theorem burgersNonuniformSsprk3Stages_weightedTotal (w u : Array ℝ) (hw : w.size = u.size)
    (hn : 0 < u.size) (hp : ∀ i : Fin w.size, 0 < w[i]) (dt : ℝ) (_hdt : 0 ≤ dt) :
    let E := FV1D.nonuniformStepArray FV1D.burgers Scalar.half dt w
    let y₂ := axpby Scalar.threeQuarters u Scalar.quarter (E (E u))
    ∀ v ∈ [E u, E (E u), y₂, E y₂, burgersNonuniformSsprk3 dt w u],
      burgersWeightedTotal w v = burgersWeightedTotal w u := by
  intro E y₂ v hv
  exact (stages3_invariant E _ (size_and_total E w _
    (fun _ => Array.size_ofFn) (firstStep_weightedTotal w (hw.symm ▸ hn) hp dt))
    (total_invariant_blend w _) u ⟨hw.symm, rfl⟩ v hv).2

omit [NeZero n] in
/-- U-B2. Both graded WENO RK2 FE outputs and the final blend conserve the total. -/
theorem burgersWenoSsprk2Stages_weightedTotal (w u : Array ℝ) (hw : w.size = u.size)
    (_hn : 0 < u.size) (hp : ∀ i : Fin w.size, 0 < w[i]) (ε : {x : ℝ // 0 < x})
    (dt : ℝ) (_hdt : 0 ≤ dt) :
    let E := burgersWenoStep ε.val dt w
    ∀ v ∈ [E u, E (E u), burgersWenoSsprk2 ε.val dt w u],
      burgersWeightedTotal w v = burgersWeightedTotal w u := by
  intro E v hv
  exact (stages2_invariant E _ (size_and_total E w _
    (fun _ => Array.size_ofFn) (wenoStep_weightedTotal w hp ε dt))
    (total_invariant_blend w _) u ⟨hw.symm, rfl⟩ v hv).2

private theorem constant_blend (n : Nat) (c a b : ℝ) (hab : a + b = 1)
    (u v : Array ℝ) (hu : u = Array.replicate n c) (hv : v = Array.replicate n c) :
    axpby a u b v = Array.replicate n c := by
  subst u v
  apply Array.ext (by simp [axpby])
  intro i hi _
  simp [axpby, ← add_mul, hab]

private theorem firstStep_constant (n : Nat) (c dt : ℝ) (w : Array ℝ) :
    FV1D.nonuniformStepArray FV1D.burgers Scalar.half dt w (Array.replicate n c) =
      Array.replicate n c := by
  apply Array.ext (by simp)
  intro i hi _
  simp [FV1D.nonuniformStepArray_eq_components, FV1D.burgers]

private theorem wenoStep_constant (w : Array ℝ) (hp : ∀ i : Fin w.size, 0 < w[i])
    (ε : {x : ℝ // 0 < x}) (dt c : ℝ) :
    burgersWenoStep ε.val dt w (Array.replicate w.size c) = Array.replicate w.size c := by
  let mesh : Mesh1D (Fin w.size) := ⟨arrayGrid w.size, fun i => widthAt w i.val,
    fun i => by rw [widthAt_of_lt w i.isLt]; exact hp i⟩
  have hc : Represents (Array.replicate w.size c) (fun _ : Fin w.size => c) :=
    ⟨by simp, fun _ => by simp⟩
  have h := wenoStage_represents w rfl hp ε dt hc
  change Represents _ ((CFDLean.FV1D.Reconstruction.gradedWeno mesh ε).step _ dt (fun _ => c)) at h
  rw [CFDLean.FV1D.Reconstruction.step_constant _
    (CFDLean.FV1D.Reconstruction.gradedWeno_constants mesh ε)] at h
  exact ((represents_iff_eq_ofFn _ _).1 h).trans ((represents_iff_eq_ofFn _ _).1 hc).symm

omit [NeZero n] in
/-- U-B3. Both graded first-order RK2 FE outputs and the final blend preserve a constant. -/
theorem burgersNonuniformSsprk2Stages_constant (w : Array ℝ) (_hn : 0 < w.size)
    (_hp : ∀ i : Fin w.size, 0 < w[i]) (dt : ℝ) (_hdt : 0 ≤ dt) (c : ℝ) :
    let u := Array.replicate w.size c
    let E := FV1D.nonuniformStepArray FV1D.burgers Scalar.half dt w
    ∀ v ∈ [E u, E (E u), burgersNonuniformSsprk2 dt w u], v = u := by
  intro u E
  exact stages2_invariant E (· = u) (fun v hv => by
    rw [hv]
    exact firstStep_constant w.size c dt w)
    (constant_blend w.size c) u rfl

omit [NeZero n] in
/-- U-B3. Every graded first-order RK3 FE output and blend preserves a constant. -/
theorem burgersNonuniformSsprk3Stages_constant (w : Array ℝ) (_hn : 0 < w.size)
    (_hp : ∀ i : Fin w.size, 0 < w[i]) (dt : ℝ) (_hdt : 0 ≤ dt) (c : ℝ) :
    let u := Array.replicate w.size c
    let E := FV1D.nonuniformStepArray FV1D.burgers Scalar.half dt w
    let y₂ := axpby Scalar.threeQuarters u Scalar.quarter (E (E u))
    ∀ v ∈ [E u, E (E u), y₂, E y₂, burgersNonuniformSsprk3 dt w u], v = u := by
  intro u E y₂
  exact stages3_invariant E (· = u) (fun v hv => by
    rw [hv]
    exact firstStep_constant w.size c dt w)
    (constant_blend w.size c) u rfl

omit [NeZero n] in
/-- U-B3. Both graded WENO RK2 FE outputs and the final blend preserve a constant. -/
theorem burgersWenoSsprk2Stages_constant (w : Array ℝ) (_hn : 0 < w.size)
    (hp : ∀ i : Fin w.size, 0 < w[i]) (ε : {x : ℝ // 0 < x}) (dt : ℝ) (_hdt : 0 ≤ dt) (c : ℝ) :
    let u := Array.replicate w.size c
    let E := burgersWenoStep ε.val dt w
    ∀ v ∈ [E u, E (E u), burgersWenoSsprk2 ε.val dt w u], v = u := by
  intro u E
  exact stages2_invariant E (· = u) (fun v hv => by
    rw [hv]
    exact wenoStep_constant w hp ε dt c)
    (constant_blend w.size c) u rfl

end CFDLean.Exec
