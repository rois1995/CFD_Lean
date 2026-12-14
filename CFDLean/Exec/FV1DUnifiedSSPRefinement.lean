import CFDLean.Exec.FV1DUnifiedSSPSpec
import CFDLean.Exec.UnifiedMUSCLRefinement

/-! Exact-real interpretation and stage guarantees of the Euler SSP compositions. -/

noncomputable section
namespace CFDLean.Exec.FV1D

open Periodic

private theorem acceptedReconstruction_eq (r : EulerReconstruction) (ε : {x : ℝ // 0 < x})
    (γ dt : ℝ) (w : Array ℝ) (u : Array (EulerState ℝ))
    (hw : w.size = u.size) (hp : ∀ i : Fin w.size, 0 < w[i]) :
    reconstructedStep (euler 1 2 γ abs Real.sqrt max) (1/2) dt w u
      (eulerCell r ε.val (positiveState γ) w u) =
      Array.ofFn ((realEulerReconstruction r (unifiedArrayMesh w hw hp) ε γ).step
        (CFDLean.FV1D.face (Euler1D.flux γ) (Euler1D.speed γ)) dt (fun i => u[i])) := by
  apply Array.ext (by simp [reconstructedStep_eq_components])
  intro i hi _
  have hn : i < u.size := by simpa [reconstructedStep_eq_components] using hi
  have h := eulerReconstructedStep_refines r γ ε dt w u hw hp ⟨i, hn⟩
  let a := reconstructedStep (euler 1 2 γ abs Real.sqrt max) (1/2) dt w u
      (eulerCell r ε.val (positiveState γ) w u)
  change a[i]?.getD 0 = _ at h
  rw [getElem?_pos a i hi, Option.getD_some] at h
  simpa only [a, unifiedArrayMesh, Array.getElem_ofFn] using h

private theorem eulerForwardEuler_eq (r : ReconstructionOption ℝ) (mesh : MeshOption ℝ)
    (γ dt : ℝ) (hg : 1 < γ) (hε : r.Regularized) (u : Array (EulerState ℝ))
    (hm : mesh.WellFormed u.size) :
    let w := mesh.toWidths u.size
    eulerForwardEuler r mesh γ Real.sqrt (positiveState γ) dt u =
      Array.ofFn (realEulerForwardEuler r hε (unifiedArrayMesh w hm.1 hm.2) γ dt (fun i => u[i])) := by
  let M := euler 1 Scalar.two γ Scalar.abs Real.sqrt Scalar.max
  have hf (L R : EulerState ℝ) :
      FV.rusanov (M.toShared L (fun _ => true)) Scalar.half () L R =
        CFDLean.FV1D.face (Euler1D.flux γ) (Euler1D.speed γ) L R :=
    eulerFace_real γ L R
  cases r with
  | firstOrder =>
    dsimp only [realEulerForwardEuler]
    cases mesh with
    | uniform dx =>
      change FV.Periodic1D.advanceFirstOrderArray M.sub M.scale
        (fun L R => FV.rusanov (M.toShared L (fun _ => true)) Scalar.half () L R) dt u (fun _ => dx) = _
      rw [FV.Periodic1D.advanceFirstOrderArray_eq]
      apply congrArg Array.ofFn
      funext i
      have hw : widthAt ((MeshOption.uniform dx).toWidths u.size) i.val = dx := by
        change widthAt (Array.replicate u.size dx) i.val = dx
        rw [widthAt_of_lt _ (by simp)]
        simp
      simp only [hf, CFDLean.FV1D.Nonuniform.firstOrderStep, CFDLean.FV1D.Nonuniform.update,
        unifiedArrayMesh, hw, Grid.next_prev]
      rfl
    | explicit w =>
      change nonuniformStepArray M Scalar.half dt w u = _
      rw [nonuniformStepArray_eq_components]
      apply congrArg Array.ofFn
      funext i
      simp only [hf, CFDLean.FV1D.Nonuniform.firstOrderStep, CFDLean.FV1D.Nonuniform.update,
        unifiedArrayMesh, Grid.next_prev]
      rfl
  | muscl L =>
    cases L
    case minmod =>
      exact acceptedReconstruction_eq .minmod ⟨1, zero_lt_one⟩ γ dt
        (mesh.toWidths u.size) u hm.1 hm.2
    all_goals exact eulerMusclStep_real_eq _ γ dt hg (mesh.toWidths u.size) u hm.1 hm.2
  | wenoJS5 ε =>
    exact acceptedReconstruction_eq .weno ⟨ε, hε⟩ γ dt (mesh.toWidths u.size) u hm.1 hm.2

private theorem blend_ofFn {n : Nat} (a b : ℝ) (U V : Fin n → EulerState ℝ) :
    eulerBlend a (Array.ofFn U) b (Array.ofFn V) = Array.ofFn (a • U + b • V) := by
  apply Array.ext (by simp [eulerBlend])
  intro i hi _
  simp only [eulerBlend, Array.getElem_zipWith, Array.getElem_ofFn]
  rfl

private theorem eulerForwardEuler_ofFn {n : Nat} (r : ReconstructionOption ℝ) (mesh : MeshOption ℝ)
    (γ dt : ℝ) (hg : 1 < γ) (hε : r.Regularized) (hm : mesh.WellFormed n)
    (U : Fin n → EulerState ℝ) :
    eulerForwardEuler r mesh γ Real.sqrt (positiveState γ) dt (Array.ofFn U) =
      Array.ofFn (realEulerForwardEuler r hε
        (unifiedArrayMesh (mesh.toWidths n) hm.1 hm.2) γ dt U) := by
  generalize he : Array.ofFn U = u
  have hn : u.size = n := he ▸ Array.size_ofFn
  subst n
  have hU : (fun i : Fin u.size => u[i]) = U := by
    funext i
    have hh := congrArg (fun a : Array (EulerState ℝ) => a[i.val]?) he
    simp only [Array.getElem?_ofFn, i.isLt, dite_eq_left, getElem?_pos u i.val i.isLt] at hh
    exact (Option.some.inj hh).symm
  rw [eulerForwardEuler_eq r mesh γ dt hg hε u hm, hU]

/-- U-S1. The native Euler SSPRK2 composition stores the matching real operator. -/
theorem eulerSsprk2Step_refines {n : Nat} (r : ReconstructionOption ℝ) (mesh : MeshOption ℝ)
    (γ dt : ℝ) (hg : 1 < γ) (_hdt : 0 ≤ dt) (hε : r.Regularized)
    (_hn : 0 < n) (hm : mesh.WellFormed n) (U : Fin n → EulerState ℝ)
    (_h₀ : EulerFieldAdmissible γ (Array.ofFn U))
    (_h₁ : EulerFieldAdmissible γ (eulerForwardEuler r mesh γ Real.sqrt (positiveState γ) dt (Array.ofFn U))) :
    eulerSsprk2Step r mesh γ Real.sqrt (positiveState γ) dt (Array.ofFn U) =
      Array.ofFn (Time.SSP.ssprk2 (realEulerForwardEuler r hε
        (unifiedArrayMesh (mesh.toWidths n) hm.1 hm.2) γ dt) U) := by
  simp only [eulerSsprk2Step, Compatibility.runLegacySchedule_ssprk2,
    eulerForwardEuler_ofFn r mesh γ dt hg hε hm, blend_ofFn, Time.SSP.ssprk2]
  rfl

/-- U-S1. The third native FE evaluation takes the SSPRK3 intermediate blend. -/
theorem eulerSsprk3Step_refines {n : Nat} (r : ReconstructionOption ℝ) (mesh : MeshOption ℝ)
    (γ dt : ℝ) (hg : 1 < γ) (_hdt : 0 ≤ dt) (hε : r.Regularized)
    (_hn : 0 < n) (hm : mesh.WellFormed n) (U : Fin n → EulerState ℝ)
    (_h₀ : EulerFieldAdmissible γ (Array.ofFn U))
    (_h₁ : EulerFieldAdmissible γ (eulerForwardEuler r mesh γ Real.sqrt (positiveState γ) dt (Array.ofFn U)))
    (_h₂ : let u := Array.ofFn U
      let E := eulerForwardEuler r mesh γ Real.sqrt (positiveState γ) dt
      EulerFieldAdmissible γ (eulerBlend Scalar.threeQuarters u Scalar.quarter (E (E u)))) :
    eulerSsprk3Step r mesh γ Real.sqrt (positiveState γ) dt (Array.ofFn U) =
      Array.ofFn (Time.SSP.ssprk3 (realEulerForwardEuler r hε
        (unifiedArrayMesh (mesh.toWidths n) hm.1 hm.2) γ dt) U) := by
  simp only [eulerSsprk3Step, Compatibility.runLegacySchedule_ssprk3,
    eulerForwardEuler_ofFn r mesh γ dt hg hε hm, blend_ofFn, Time.SSP.ssprk3]
  rfl

open scoped BigOperators

private theorem realForwardEuler_weighted {I : Type} [Fintype I] (r : ReconstructionOption ℝ)
    (hε : r.Regularized) (m : Mesh1D I) (γ dt : ℝ) (U : I → EulerState ℝ) :
    ∑ i, m.width i • realEulerForwardEuler r hε m γ dt U i = ∑ i, m.width i • U i := by
  let H := CFDLean.FV1D.face (Euler1D.flux γ) (Euler1D.speed γ)
  cases r
  case firstOrder =>
    exact CFDLean.FV1D.Nonuniform.firstOrderStep_weighted_sum m H dt U
  case muscl L =>
    cases L
    case minmod =>
      exact CFDLean.FV1D.Reconstruction.step_weighted_sum (realEulerReconstruction .minmod m ⟨1, zero_lt_one⟩ γ)
        H dt U
    all_goals exact CFDLean.FV1D.Reconstruction.step_weighted_sum (realEulerMusclReconstruction _ m γ) H dt U
  case wenoJS5 ε =>
    exact CFDLean.FV1D.Reconstruction.step_weighted_sum (realEulerReconstruction .weno m ⟨ε, hε⟩ γ) H dt U

private theorem forwardEuler_weighted (r : ReconstructionOption ℝ) (mesh : MeshOption ℝ)
    (γ dt : ℝ) (hg : 1 < γ) (hε : r.Regularized) (u : Array (EulerState ℝ))
    (hm : mesh.WellFormed u.size) :
    let w := mesh.toWidths u.size
    eulerWeightedTotals w (eulerForwardEuler r mesh γ Real.sqrt (positiveState γ) dt u) =
      eulerWeightedTotals w u := by
  intro w
  rw [eulerForwardEuler_eq r mesh γ dt hg hε u hm, eulerWeightedTotals_eq_ofFn]
  exact realForwardEuler_weighted r hε (unifiedArrayMesh (mesh.toWidths u.size) hm.1 hm.2) γ dt
    (fun i => u[i])

private theorem field_eq_ofFn {n : Nat} (u : Array (EulerState ℝ)) (hu : u.size = n) :
    u = Array.ofFn (fun i : Fin n => u[i.val]'(by rw [hu]; exact i.isLt)) := by
  apply Array.ext (by simp [hu])
  intro i hi _
  simp

private theorem weightedBlend (w : Array ℝ) (a b : ℝ) (x y : Array (EulerState ℝ))
    (h : x.size = y.size) :
    eulerWeightedTotals w (eulerBlend a x b y) =
      a • eulerWeightedTotals w x + b • eulerWeightedTotals w y := by
  let U (i : Fin x.size) := x[i]
  let V (i : Fin x.size) := y[i.val]'(by rw [← h]; exact i.isLt)
  have hx : x = Array.ofFn U := field_eq_ofFn x rfl
  have hy : y = Array.ofFn V := field_eq_ofFn y h.symm
  -- Apply the representation equations to the complete blend identity.
  have he : eulerWeightedTotals w (eulerBlend a (Array.ofFn U) b (Array.ofFn V)) =
      a • eulerWeightedTotals w (Array.ofFn U) + b • eulerWeightedTotals w (Array.ofFn V) := by
    simp only [blend_ofFn, eulerWeightedTotals_eq_ofFn, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    funext k
    change widthAt w i.val * (a * U i k + b * V i k) =
      a * (widthAt w i.val * U i k) + b * (widthAt w i.val * V i k)
    ring
  exact hx ▸ hy ▸ he

private theorem eulerStages2Invariant
    (E : Array (EulerState ℝ) → Array (EulerState ℝ)) (P : Array (EulerState ℝ) → Prop)
    (hE : ∀ u, P u → P (E u))
    (hblend : ∀ a b : ℝ, a + b = 1 → ∀ u v, P u → P v → P (eulerBlend a u b v))
    (u : Array (EulerState ℝ)) (hu : P u) :
    ∀ v ∈ [E u, E (E u), eulerBlend (1/2) u (1/2) (E (E u))], P v := by
  have h1 := hE u hu
  have h2 := hE _ h1
  have ho := hblend (1/2) (1/2) (by norm_num) u _ hu h2
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl)
  · exact h1
  · exact h2
  · exact ho

private theorem eulerStages3Invariant
    (E : Array (EulerState ℝ) → Array (EulerState ℝ)) (P : Array (EulerState ℝ) → Prop)
    (hE : ∀ u, P u → P (E u))
    (hblend : ∀ a b : ℝ, a + b = 1 → ∀ u v, P u → P v → P (eulerBlend a u b v))
    (u : Array (EulerState ℝ)) (hu : P u) :
    let y₂ := eulerBlend (3/4) u (1/4) (E (E u))
    ∀ v ∈ [E u, E (E u), y₂, E y₂, eulerBlend (1/3) u (2/3) (E y₂)], P v := by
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

private def EulerHasTotal (w : Array ℝ) (n : Nat) (t : EulerState ℝ) (u : Array (EulerState ℝ)) : Prop :=
  u.size = n ∧ eulerWeightedTotals w u = t

private theorem totalInvariant_FE (r : ReconstructionOption ℝ) (mesh : MeshOption ℝ)
    (γ dt : ℝ) (hg : 1 < γ) (hε : r.Regularized) {n : Nat}
    (hm : mesh.WellFormed n) (t : EulerState ℝ) (u : Array (EulerState ℝ))
    (hu : EulerHasTotal (mesh.toWidths n) n t u) :
    EulerHasTotal (mesh.toWidths n) n t
      (eulerForwardEuler r mesh γ Real.sqrt (positiveState γ) dt u) := by
  have huSize := hu.1
  have hmu : mesh.WellFormed u.size := by rw [huSize]; exact hm
  have h := forwardEuler_weighted r mesh γ dt hg hε u hmu
  simp only [huSize] at h
  exact ⟨by simpa using huSize, h.trans hu.2⟩

private theorem totalInvariant_blend (w : Array ℝ) (n : Nat) (t : EulerState ℝ)
    (a b : ℝ) (h : a + b = 1) (u v : Array (EulerState ℝ))
    (hu : EulerHasTotal w n t u) (hv : EulerHasTotal w n t v) :
    EulerHasTotal w n t (eulerBlend a u b v) := by
  refine ⟨by simp [eulerBlend, hu.1, hv.1], ?_⟩
  rw [weightedBlend w a b u v (hu.1.trans hv.1.symm), hu.2, hv.2, ← add_smul, h, one_smul]

/-- U-S2. Both FE outputs and the final blend preserve the three weighted totals. -/
theorem eulerSsprk2Stages_weightedTotals (r : ReconstructionOption ℝ) (mesh : MeshOption ℝ)
    (γ dt : ℝ) (hg : 1 < γ) (_hdt : 0 ≤ dt) (hε : r.Regularized) (u : Array (EulerState ℝ))
    (_hn : 0 < u.size) (hm : mesh.WellFormed u.size) :
    let w := mesh.toWidths u.size
    let E := eulerForwardEuler r mesh γ Real.sqrt (positiveState γ) dt
    ∀ v ∈ [E u, E (E u), eulerSsprk2Step r mesh γ Real.sqrt (positiveState γ) dt u],
      eulerWeightedTotals w v = eulerWeightedTotals w u := by
  intro w E v hv
  exact (eulerStages2Invariant E _ (totalInvariant_FE r mesh γ dt hg hε hm _)
    (totalInvariant_blend w u.size _) u ⟨rfl, rfl⟩ v hv).2

/-- U-S2. Each RK3 FE output and each blend preserves the three weighted totals. -/
theorem eulerSsprk3Stages_weightedTotals (r : ReconstructionOption ℝ) (mesh : MeshOption ℝ)
    (γ dt : ℝ) (hg : 1 < γ) (_hdt : 0 ≤ dt) (hε : r.Regularized) (u : Array (EulerState ℝ))
    (_hn : 0 < u.size) (hm : mesh.WellFormed u.size) :
    let w := mesh.toWidths u.size
    let E := eulerForwardEuler r mesh γ Real.sqrt (positiveState γ) dt
    let y₂ := eulerBlend Scalar.threeQuarters u Scalar.quarter (E (E u))
    ∀ v ∈ [E u, E (E u), y₂, E y₂, eulerSsprk3Step r mesh γ Real.sqrt (positiveState γ) dt u],
      eulerWeightedTotals w v = eulerWeightedTotals w u := by
  intro w E y₂ v hv
  exact (eulerStages3Invariant E _ (totalInvariant_FE r mesh γ dt hg hε hm _)
    (totalInvariant_blend w u.size _) u ⟨rfl, rfl⟩ v hv).2

private theorem acceptedEulerPair_constant {I : Type} (r : EulerReconstruction) (m : Mesh1D I)
    (ε : {x : ℝ // 0 < x}) (γ : ℝ) (c : EulerState ℝ) (i : I) :
    realEulerPair r m ε γ (fun _ => c) i = (c, c) := by
  let R : CFDLean.FV1D.Reconstruction m ℝ :=
    match r with
    | .minmod => CFDLean.FV1D.Reconstruction.muscl m CFDLean.Scalar.FiniteVolume.minmod
    | .weno => CFDLean.FV1D.Reconstruction.gradedWeno m ε
  have hc : R.PreservesConstants := by
    cases r
    case minmod => exact CFDLean.FV1D.Reconstruction.muscl_constants _ _ (by simp [CFDLean.Scalar.FiniteVolume.minmod])
    case weno => exact CFDLean.FV1D.Reconstruction.gradedWeno_constants m ε
  change selectEulerPair (positiveState γ) c
    (fun k => (R.traces (fun _ => c k) (m.grid.prev i)).2)
    (fun k => (R.traces (fun _ => c k) i).1) = (c, c)
  have hl : (fun k : Fin 3 => (R.traces (fun _ => c k) (m.grid.prev i)).2) = c :=
    funext fun k => congrArg Prod.snd (hc (c k) (m.grid.prev i))
  have hr : (fun k : Fin 3 => (R.traces (fun _ => c k) i).1) = c :=
    funext fun k => congrArg Prod.fst (hc (c k) i)
  rw [hl, hr]
  simp [selectEulerPair]

private theorem acceptedEulerReconstruction_constant {I : Type} (r : EulerReconstruction) (m : Mesh1D I)
    (ε : {x : ℝ // 0 < x}) (γ : ℝ) : (realEulerReconstruction r m ε γ).PreservesConstants := by
  intro c i
  simp [realEulerReconstruction, acceptedEulerPair_constant]

private theorem realForwardEuler_constant {I : Type} (r : ReconstructionOption ℝ)
    (hε : r.Regularized) (m : Mesh1D I) (γ dt : ℝ) (c : EulerState ℝ) :
    realEulerForwardEuler r hε m γ dt (fun _ => c) = fun _ => c := by
  let H := CFDLean.FV1D.face (Euler1D.flux γ) (Euler1D.speed γ)
  have hc (L : Limiter) : (realEulerMusclReconstruction L m γ).PreservesConstants := by
    intro x i
    simp [realEulerMusclReconstruction, realEulerMusclPair_constant]
  cases r
  case firstOrder =>
    exact CFDLean.FV1D.Nonuniform.firstOrderStep_constant m H dt c
  case muscl L =>
    cases L
    case minmod =>
      exact CFDLean.FV1D.Reconstruction.step_constant _
        (acceptedEulerReconstruction_constant .minmod m ⟨1, zero_lt_one⟩ γ) H dt c
    all_goals exact CFDLean.FV1D.Reconstruction.step_constant _ (hc _) H dt c
  case wenoJS5 ε =>
    exact CFDLean.FV1D.Reconstruction.step_constant _
      (acceptedEulerReconstruction_constant .weno m ⟨ε, hε⟩ γ) H dt c

private theorem forwardEuler_constant (r : ReconstructionOption ℝ) (mesh : MeshOption ℝ)
    (γ dt : ℝ) (hg : 1 < γ) (hε : r.Regularized) (n : Nat) (hm : mesh.WellFormed n) (c : EulerState ℝ) :
    eulerForwardEuler r mesh γ Real.sqrt (positiveState γ) dt (Array.replicate n c) =
      Array.replicate n c := by
  have h := eulerForwardEuler_ofFn r mesh γ dt hg hε hm (fun _ => c)
  rw [realForwardEuler_constant] at h
  have hc : Array.ofFn (fun _ : Fin n => c) = Array.replicate n c := by
    apply Array.ext (by simp)
    intro i hi _
    simp
  simpa only [hc] using h

private theorem constantBlend (n : Nat) (c : EulerState ℝ) (a b : ℝ) (h : a + b = 1)
    (u v : Array (EulerState ℝ)) (hu : u = Array.replicate n c) (hv : v = Array.replicate n c) :
    eulerBlend a u b v = Array.replicate n c := by
  subst u v
  apply Array.ext (by simp [eulerBlend])
  intro i hi _
  simp [eulerBlend, ← add_mul, h]

/-- U-S3. Both RK2 FE outputs and the final blend preserve an admissible constant. -/
theorem eulerSsprk2Stages_constant (r : ReconstructionOption ℝ) (mesh : MeshOption ℝ)
    (γ dt : ℝ) (hg : 1 < γ) (_hdt : 0 ≤ dt) (hε : r.Regularized) (n : Nat)
    (_hn : 0 < n) (hm : mesh.WellFormed n) (c : EulerState ℝ) (_hc : (Euler1D.decode c).Admissible γ) :
    let u := Array.replicate n c
    let E := eulerForwardEuler r mesh γ Real.sqrt (positiveState γ) dt
    ∀ v ∈ [E u, E (E u), eulerSsprk2Step r mesh γ Real.sqrt (positiveState γ) dt u], v = u := by
  intro u E
  exact eulerStages2Invariant E (· = u) (fun v hv => by
    rw [hv]
    exact forwardEuler_constant r mesh γ dt hg hε n hm c) (constantBlend n c) u rfl

/-- U-S3. Each RK3 FE output and each blend preserves an admissible constant. -/
theorem eulerSsprk3Stages_constant (r : ReconstructionOption ℝ) (mesh : MeshOption ℝ)
    (γ dt : ℝ) (hg : 1 < γ) (_hdt : 0 ≤ dt) (hε : r.Regularized) (n : Nat)
    (_hn : 0 < n) (hm : mesh.WellFormed n) (c : EulerState ℝ) (_hc : (Euler1D.decode c).Admissible γ) :
    let u := Array.replicate n c
    let E := eulerForwardEuler r mesh γ Real.sqrt (positiveState γ) dt
    let y₂ := eulerBlend Scalar.threeQuarters u Scalar.quarter (E (E u))
    ∀ v ∈ [E u, E (E u), y₂, E y₂, eulerSsprk3Step r mesh γ Real.sqrt (positiveState γ) dt u], v = u := by
  intro u E y₂
  exact eulerStages3Invariant E (· = u) (fun v hv => by
    rw [hv]
    exact forwardEuler_constant r mesh γ dt hg hε n hm c) (constantBlend n c) u rfl

private theorem pairAdmissible (r : ReconstructionOption ℝ) (γ : ℝ) (w : Array ℝ)
    (u : Array (EulerState ℝ)) (hu : EulerFieldAdmissible γ u) (i : Fin u.size) :
    let pair := eulerSelectedPair r (positiveState γ) w u i
    (Euler1D.decode pair.1).Admissible γ ∧ (Euler1D.decode pair.2).Admissible γ := by
  have h := (positiveState_iff_m1 γ u[i]).2 (hu i)
  cases r
  case firstOrder => exact ⟨hu i, hu i⟩
  case muscl L =>
    cases L <;> simp only [eulerSelectedPair, ← positiveState_iff_m1]
    case minmod =>
      unfold eulerCell
      exact selectEulerPair_valid _ _ _ _ h
    all_goals
      rw [eulerMusclCell_eq]
      exact selectEulerPair_valid _ _ _ _ h
  case wenoJS5 ε =>
    simp only [eulerSelectedPair, eulerCell, ← positiveState_iff_m1]
    exact selectEulerPair_valid _ _ _ _ h

/-- Admissibility of the right trace of the owner and left trace of its successor. -/
def EulerFacesAdmissible (r : ReconstructionOption ℝ) (mesh : MeshOption ℝ) (γ : ℝ)
    (u : Array (EulerState ℝ)) : Prop :=
  ∀ i : Fin u.size,
    let w := mesh.toWidths u.size
    let left := (eulerSelectedPair r (positiveState γ) w u i).2
    let right := (eulerSelectedPair r (positiveState γ) w u (nextIdx i)).1
    (Euler1D.decode left).Admissible γ ∧ (Euler1D.decode right).Admissible γ

private theorem facesAdmissible (r : ReconstructionOption ℝ) (mesh : MeshOption ℝ) (γ : ℝ)
    (v : Array (EulerState ℝ)) (hv : EulerFieldAdmissible γ v) :
    EulerFacesAdmissible r mesh γ v := fun i =>
  ⟨(pairAdmissible r γ (mesh.toWidths v.size) v hv i).2,
    (pairAdmissible r γ (mesh.toWidths v.size) v hv (nextIdx i)).1⟩

/-- U-S4. Each RK2 FE input has admissible selected face traces when its own means are admissible. -/
theorem eulerSsprk2Stage_tracesAdmissible (r : ReconstructionOption ℝ) (mesh : MeshOption ℝ)
    (γ dt : ℝ) (_hg : 1 < γ) (_hdt : 0 ≤ dt) (_hε : r.Regularized)
    (u : Array (EulerState ℝ)) (_hn : 0 < u.size) (_hm : mesh.WellFormed u.size) :
    let E := eulerForwardEuler r mesh γ Real.sqrt (positiveState γ) dt
    ∀ v ∈ [u, E u], EulerFieldAdmissible γ v → EulerFacesAdmissible r mesh γ v :=
  fun _ _ hv => facesAdmissible r mesh γ _ hv

/-- U-S4. The RK3 final FE evaluation selects traces from the intermediate blend. -/
theorem eulerSsprk3Stage_tracesAdmissible (r : ReconstructionOption ℝ) (mesh : MeshOption ℝ)
    (γ dt : ℝ) (_hg : 1 < γ) (_hdt : 0 ≤ dt) (_hε : r.Regularized)
    (u : Array (EulerState ℝ)) (_hn : 0 < u.size) (_hm : mesh.WellFormed u.size) :
    let E := eulerForwardEuler r mesh γ Real.sqrt (positiveState γ) dt
    let y₂ := eulerBlend Scalar.threeQuarters u Scalar.quarter (E (E u))
    ∀ v ∈ [u, E u, y₂], EulerFieldAdmissible γ v → EulerFacesAdmissible r mesh γ v :=
  fun _ _ hv => facesAdmissible r mesh γ _ hv

end CFDLean.Exec.FV1D
