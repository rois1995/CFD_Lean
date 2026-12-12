import CFDLean.Exec.UnifiedMUSCL
import CFDLean.Exec.UnifiedMUSCLSpec

/-! Exact-real interpretation of the FV1D-U Euler MUSCL kernel. -/

noncomputable section
namespace CFDLean.Exec.FV1D

open Periodic

private theorem triple_eta (f : EulerState ℝ) : triple (f 0) (f 1) (f 2) = f := by
  funext k
  fin_cases k <;> rfl

/-- U-L1. Both selected Euler MUSCL traces agree with the exact-real pair. -/
theorem eulerMusclCell_refines (L : Limiter) (γ : ℝ) (_hg : 1 < γ) (w : Array ℝ)
    (u : Array (EulerState ℝ)) (hw : w.size = u.size) (hp : ∀ i : Fin w.size, 0 < w[i])
    (i : Fin u.size) :
    eulerMusclCell L (positiveState γ) w u i =
      realEulerMusclPair L (unifiedArrayMesh w hw hp) γ (fun j => u[j]) i := by
  rw [eulerMusclCell_eq]
  let m := unifiedArrayMesh w hw hp
  let s (k : Fin 3) := CFDLean.FV1D.Nonuniform.slope m L.slopeFn (fun j => u[j] k) i / 2
  have two : (Scalar.two : ℝ) = 2 := rfl
  have norm (x y z : ℝ) : 2 * x / (y + z) = x / ((y + z) / 2) := by
    rw [div_div_eq_mul_div]
    ring
  let pair (k : Fin 3) : ℝ × ℝ :=
    let v := u.map (fun q => q k)
    let j : Fin v.size := Fin.cast Array.size_map.symm i
    let hs := limiterSlope L (nuBackDiff w v j) (nuFwdDiff w v j) / Scalar.two
    (v[j] - hs, v[j] + hs)
  have component (k : Fin 3) : pair k = (u[i] k - s k, u[i] k + s k) := by
    simp only [s, CFDLean.FV1D.Nonuniform.slope, CFDLean.FV1D.Nonuniform.backDiff,
      CFDLean.FV1D.Nonuniform.fwdDiff, Mesh1D.spacing, Grid.next_prev]
    simp [pair, nuBackDiff, nuFwdDiff, m, unifiedArrayMesh, arrayGrid,
      Grid.prev, prevIdx, nextIdx, Fin.getElem_fin, two, norm, smul_eq_mul, limiterSlope_eq]
    rfl
  change selectEulerPair _ _ (triple (pair 0).1 (pair 1).1 (pair 2).1)
      (triple (pair 0).2 (pair 1).2 (pair 2).2) =
    selectEulerPair _ _ (fun k => u[i] k - s k) (fun k => u[i] k + s k)
  rw [component 0, component 1, component 2]
  exact congrArg₂ (selectEulerPair (positiveState γ) u[i])
    (triple_eta (fun k => u[i] k - s k)) (triple_eta (fun k => u[i] k + s k))

private theorem eulerMusclStep_real (L : Limiter) (γ dt : ℝ) (hg : 1 < γ) (w : Array ℝ)
    (u : Array (EulerState ℝ)) (hw : w.size = u.size) (hp : ∀ i : Fin w.size, 0 < w[i]) :
    eulerMusclStep L γ Real.sqrt (positiveState γ) dt w u =
      Array.ofFn ((realEulerMusclReconstruction L (unifiedArrayMesh w hw hp) γ).step
        (CFDLean.FV1D.face (Euler1D.flux γ) (Euler1D.speed γ)) dt (fun i => u[i])) := by
  have hf (L R : EulerState ℝ) :
      FV.rusanov ((euler 1 Scalar.two γ Scalar.abs Real.sqrt Scalar.max).toShared L (fun _ => true))
        Scalar.half () L R = CFDLean.FV1D.face (Euler1D.flux γ) (Euler1D.speed γ) L R :=
    eulerFace_real γ L R
  rw [eulerMusclStep_eq_reconstructedStep]
  rw [reconstructedStep_eq_components]
  apply congrArg Array.ofFn
  funext i
  simp only [Vector.getElem_ofFn, Fin.getElem_fin, eulerMusclCell_refines L γ hg w u hw hp,
    hf, CFDLean.FV1D.Reconstruction.step, CFDLean.FV1D.Nonuniform.update, realEulerMusclReconstruction]
  rfl

/-- The Euler MUSCL forward evaluation is exact even when the real input is inadmissible. -/
alias eulerMusclStep_real_eq := eulerMusclStep_real

/-- U-L2. The Euler MUSCL update represents the exact-real step in length and every component. -/
theorem eulerMusclStep_refines (L : Limiter) (γ dt : ℝ) (hg : 1 < γ) (_hdt : 0 ≤ dt)
    (w : Array ℝ) (u : Array (EulerState ℝ)) (_hn : 0 < u.size)
    (hw : w.size = u.size) (hp : ∀ i : Fin w.size, 0 < w[i])
    (_ha : ∀ i : Fin u.size, (Euler1D.decode u[i]).Admissible γ) :
    eulerMusclStep L γ Real.sqrt (positiveState γ) dt w u =
      Array.ofFn ((realEulerMusclReconstruction L (unifiedArrayMesh w hw hp) γ).step
        (CFDLean.FV1D.face (Euler1D.flux γ) (Euler1D.speed γ)) dt (fun i => u[i])) :=
  eulerMusclStep_real L γ dt hg w u hw hp

/-- U-L4. Paired fallback protects both endpoints of an admissible owner. -/
theorem eulerMusclCell_admissible (L : Limiter) (γ : ℝ) (_hg : 1 < γ) (w : Array ℝ)
    (u : Array (EulerState ℝ)) (_hw : w.size = u.size) (_hp : ∀ i : Fin w.size, 0 < w[i])
    (i : Fin u.size) (hi : (Euler1D.decode u[i]).Admissible γ) :
    let q := eulerMusclCell L (positiveState γ) w u i
    (Euler1D.decode q.1).Admissible γ ∧ (Euler1D.decode q.2).Admissible γ := by
  rw [eulerMusclCell_eq]
  simp only [← positiveState_iff_m1]
  exact selectEulerPair_valid _ _ _ _ ((positiveState_iff_m1 γ u[i]).2 hi)

private theorem realEulerMusclPair_const {I : Type} (L : Limiter) (m : Mesh1D I) (γ : ℝ)
    (c : EulerState ℝ) (i : I) : realEulerMusclPair L m γ (fun _ => c) i = (c, c) := by
  have hs : L.slopeFn 0 0 = 0 := by
    cases L <;> simp [Limiter.slopeFn, CFDLean.Scalar.FiniteVolume.centralSlope,
      CFDLean.Scalar.FiniteVolume.limitedSlope]
  simp [realEulerMusclPair, CFDLean.FV1D.Nonuniform.slope, CFDLean.FV1D.Nonuniform.backDiff,
    CFDLean.FV1D.Nonuniform.fwdDiff, hs, selectEulerPair]

/-- The selected exact MUSCL pair agrees on a constant field. -/
alias realEulerMusclPair_constant := realEulerMusclPair_const

/-- U-L5. The selected left and right MUSCL traces preserve an admissible constant. -/
theorem eulerMusclCell_constant (L : Limiter) (γ : ℝ) (hg : 1 < γ) (w : Array ℝ)
    (u : Array (EulerState ℝ)) (hw : w.size = u.size) (hp : ∀ i : Fin w.size, 0 < w[i])
    (c : EulerState ℝ) (_ha : (Euler1D.decode c).Admissible γ) (hc : ∀ i : Fin u.size, u[i] = c)
    (i : Fin u.size) : eulerMusclCell L (positiveState γ) w u i = (c, c) := by
  rw [eulerMusclCell_refines L γ hg w u hw hp, funext hc]
  exact realEulerMusclPair_const L (unifiedArrayMesh w hw hp) γ c i

/-- U-L5. The MUSCL Forward Euler update preserves an admissible constant array. -/
theorem eulerMusclStep_constant (L : Limiter) (γ dt : ℝ) (hg : 1 < γ) (_hdt : 0 ≤ dt)
    (w : Array ℝ) (u : Array (EulerState ℝ)) (_hn : 0 < u.size)
    (hw : w.size = u.size) (hp : ∀ i : Fin w.size, 0 < w[i])
    (c : EulerState ℝ) (_ha : (Euler1D.decode c).Admissible γ) (hc : ∀ i : Fin u.size, u[i] = c) :
    eulerMusclStep L γ Real.sqrt (positiveState γ) dt w u = u := by
  have constant : ∀ x : EulerState ℝ,
      (realEulerMusclReconstruction L (unifiedArrayMesh w hw hp) γ).traces (fun _ => x) =
        fun _ => (x, x) := by
    intro x
    funext i
    simp [realEulerMusclReconstruction, realEulerMusclPair_const]
  rw [eulerMusclStep_real L γ dt hg w u hw hp, funext hc,
    CFDLean.FV1D.Reconstruction.step_constant _ (fun x i => congrFun (constant x) i)]
  apply Array.ext (by simp)
  intro j hj hu
  simp only [Array.getElem_ofFn]
  exact (hc ⟨j, hu⟩).symm

open scoped BigOperators

/-- The three exact weighted totals, using the periodic cell weights of the input array. -/
def eulerWeightedTotals (w : Array ℝ) (u : Array (EulerState ℝ)) : EulerState ℝ :=
  ∑ i : Fin u.size, widthAt w i.val • u[i]

private theorem eulerWeightedTotals_ofFn {n : Nat} (w : Array ℝ) (U : Fin n → EulerState ℝ) :
    eulerWeightedTotals w (Array.ofFn U) = ∑ i : Fin n, widthAt w i.val • U i := by
  unfold eulerWeightedTotals
  refine Fintype.sum_equiv (finCongr Array.size_ofFn) _ _ ?_
  intro i
  simp [finCongr, Fin.getElem_fin]
  rfl

/-- A stored Euler field has the weighted totals of its finite-indexed representation. -/
alias eulerWeightedTotals_eq_ofFn := eulerWeightedTotals_ofFn

/-- U-L6. The same oriented flux occurs in both adjacent updates, preserving each weighted total. -/
theorem eulerMusclStep_weightedTotals (L : Limiter) (γ dt : ℝ) (hg : 1 < γ) (_hdt : 0 ≤ dt)
    (w : Array ℝ) (u : Array (EulerState ℝ)) (_hn : 0 < u.size)
    (hw : w.size = u.size) (hp : ∀ i : Fin w.size, 0 < w[i]) (k : Fin 3) :
    eulerWeightedTotals w (eulerMusclStep L γ Real.sqrt (positiveState γ) dt w u) k =
      eulerWeightedTotals w u k := by
  rw [eulerMusclStep_real L γ dt hg w u hw hp, eulerWeightedTotals_ofFn]
  exact congrFun (CFDLean.FV1D.Reconstruction.step_weighted_sum
    (realEulerMusclReconstruction L (unifiedArrayMesh w hw hp) γ)
    (CFDLean.FV1D.face (Euler1D.flux γ) (Euler1D.speed γ)) dt (fun i => u[i])) k

end CFDLean.Exec.FV1D
