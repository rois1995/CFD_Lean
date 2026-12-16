import CFDLean.Exec.E1.ShadowBurgers

/-! Transport a scalar shadow's inherited L¹ radius through every SSPRK3 slot. -/

namespace CFDLean.Exec.FV.Contracts.LongHorizon

open CFDLean.Time CFDLean.Exec.E1.Restart
open CFDLean.Burgers.Rusanov

noncomputable def shadowSlots {n : Nat} (forward : (Fin n → ℝ) → Fin n → ℝ)
    (u : Fin n → ℝ) : Vector (Fin n → ℝ) 6 :=
  let first := forward u
  let second := forward first
  let blend := mix (3/4) u (1/4) second
  let last := forward blend
  #v[u, first, second, blend, last, mix (1/3) u (2/3) last]

private theorem mixedBound {n : Nat} {left right : Fin n → ℝ} {a b A : ℝ}
    (la : 0 ≤ a) (lb : 0 ≤ b) (sum : a + b = 1)
    (hl : left ∈ Set.Icc (fun _ => -A) (fun _ => A))
    (hr : right ∈ Set.Icc (fun _ => -A) (fun _ => A)) :
    mix a left b right ∈ Set.Icc (fun _ => -A) (fun _ => A) := by
  exact (convex_Icc _ _) hl hr la lb sum

theorem shadowSlots_l1_le {n : Nat} (grid : CFDLean.Periodic.Grid (Fin n)) {dx dt A : ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hA : 0 ≤ A) (cfl : 4*A*dt ≤ dx)
    {u center : Fin n → ℝ}
    (hu : u ∈ Set.Icc (fun _ => -A) (fun _ => A))
    (hc : center ∈ Set.Icc (fun _ => -A) (fun _ => A)) (i : Fin 6) :
    l1Distance (shadowSlots (eulerStep grid dx dt) u)[i]
      (shadowSlots (eulerStep grid dx dt) center)[i] ≤ l1Distance u center := by
  let step := eulerStep grid dx dt
  have invariant {v : Fin n → ℝ} (hv : v ∈ Set.Icc (fun _ => -A) (fun _ => A)) :
      step v ∈ Set.Icc (fun _ => -A) (fun _ => A) :=
    eulerStep_mem_sharedBox grid hdx hdt hA cfl hv
  have contract {v w : Fin n → ℝ}
      (hv : v ∈ Set.Icc (fun _ => -A) (fun _ => A)) (hw : w ∈ Set.Icc (fun _ => -A) (fun _ => A)) :
      l1Distance (step v) (step w) ≤ l1Distance v w :=
    eulerStep_l1_contraction grid hdx hdt cfl hv hw
  have d1 := contract hu hc
  have d2 := contract (invariant hu) (invariant hc)
  let blend (state : Fin n → ℝ) := mix (3/4) state (1/4) (step (step state))
  have within (state : Fin n → ℝ) (inBox : state ∈ Set.Icc (fun _ => -A) (fun _ => A)) :
      blend state ∈ Set.Icc (fun _ => -A) (fun _ => A) :=
    mixedBound (by norm_num) (by norm_num) (by norm_num) inBox (invariant (invariant inBox))
  have d3 : l1Distance (blend u) (blend center) ≤ l1Distance u center := by
    have mixBound := mix_distance (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num : (0 : ℝ) ≤ 1/4)
      u center (step (step u)) (step (step center))
    exact mixBound.trans (by linarith only [d1, d2])
  have d4 := contract (within u hu) (within center hc)
  have d5 := mix_distance (by norm_num : (0 : ℝ) ≤ 1/3) (by norm_num : (0 : ℝ) ≤ 2/3)
    u center (step (blend u)) (step (blend center))
  fin_cases i
  · exact le_rfl
  · exact d1
  · exact d2.trans d1
  · exact d3
  · exact d4.trans d3
  · exact d5.trans (by linarith only [d3, d4])

end CFDLean.Exec.FV.Contracts.LongHorizon
