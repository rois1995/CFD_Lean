import CFDLean.Exec.FV.Contracts.Euler

noncomputable section
namespace CFDLean.Exec.FV.Contracts

open Periodic1D
variable {S : Type} [AddCommGroup S] [Module ℝ S] {n : ℕ}

private theorem blend_mem (model : Model ℝ ℝ S) (ops : RealStateOps model)
    {K : Set S} (convex : Convex ℝ K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    {u v : Fin n → S} (hu : ∀ i, u i ∈ K) (hv : ∀ i, v i ∈ K) (i : Fin n) :
    blend (m := mesh (fun _ : Fin n => (1 : ℝ)) 1) model a u b v i ∈ K := by
  simpa only [blend, ops.add, ops.scale] using convex (hu i) (hv i) ha hb hs

variable (model : Model ℝ ℝ S) (ops : RealStateOps model)
variable {K : Set S} (convex : Convex ℝ K) (E : (Fin n → S) → Fin n → S) (safe : (Fin n → S) → Prop)
variable (forward : ∀ v, (∀ i, v i ∈ K) → safe v → ∀ i, E v i ∈ K)
include ops convex forward

theorem ssprk2_mem (u : Fin n → S) (hu : ∀ i, u i ∈ K) (s0 : safe u) (s1 : safe (E u)) (c : Fin n) :
    runTableau (M := Id) (ssprk2Tableau (1 : ℝ)) (T := Unit) (fun _ _ _ => ())
      (fun _ _ _ => E) (fun _ => blend (m := mesh (fun _ : Fin n => (1 : ℝ)) 1) model) () () u c ∈ K := by
  rw [ssprk2Tableau_autonomous]
  exact blend_mem model ops convex (by change 0 ≤ (1/2 : ℝ); norm_num)
    (by change 0 ≤ (1/2 : ℝ); norm_num) (by change (1/2 : ℝ)+1/2=1; norm_num)
    hu (forward _ (forward _ hu s0) s1) c

theorem ssprk3_mem (u : Fin n → S) (hu : ∀ i, u i ∈ K) (s0 : safe u) (s1 : safe (E u))
    (s2 : safe (blend (m := mesh (fun _ : Fin n => (1 : ℝ)) 1) model (3/4) u (1/4) (E (E u)))) (c : Fin n) :
    runTableau (M := Id) (ssprk3Tableau (1 : ℝ)) (T := Unit) (fun _ _ _ => ())
      (fun _ _ _ => E) (fun _ => blend (m := mesh (fun _ : Fin n => (1 : ℝ)) 1) model) () () u c ∈ K := by
  rw [ssprk3Tableau_autonomous]
  have hy := blend_mem model ops convex (a := 3/4) (b := 1/4) (by norm_num) (by norm_num) (by norm_num)
    hu (forward _ (forward _ hu s0) s1)
  exact blend_mem model ops convex (a := 1/3) (b := 2/3) (by norm_num) (by norm_num) (by norm_num)
    hu (forward _ hy s2) c

end CFDLean.Exec.FV.Contracts

namespace CFDLean.Exec.FV.Contracts

open Euler1D Periodic1D

abbrev eulerRun {n : ℕ} (scheme : ShuOsherTableau ℝ) (γ dx dt : ℝ) (u : Fin n → Vector 3) : Fin n → Vector 3 :=
  (periodicRun (fun _ => dx) 1 (eulerModel γ) (conservedComponents ℝ 3) firstOrder
    (fun i => #[i]) (rusanov (eulerModel γ) (1/2)) scheme 0 dt u).get

variable {n : ℕ} (γ dx dt : ℝ) (hg : 1 < γ) (hdx : 0 < dx) (hdt : 0 ≤ dt)
variable (u : Fin n → Vector 3) (hu : ∀ i, (decode (u i)).Admissible γ)
variable (s0 : eulerCFL γ dx dt u) (s1 : eulerCFL γ dx dt (eulerStep γ dx dt u))
include hg hdx hdt hu s0 s1

theorem euler_ssprk2_admissible (c : Fin n) :
    (decode (eulerRun (ssprk2Tableau 1) γ dx dt u c)).Admissible γ := by
  rw [eulerRun, periodicRun_get]
  exact ssprk2_mem (eulerModel γ) (eulerOps γ) (eulerDomain_convex γ hg) (eulerStep γ dx dt)
    (eulerCFL γ dx dt) (euler_admissible γ dx dt hg hdx hdt) u hu s0 s1 c

theorem euler_ssprk3_admissible
    (s2 : eulerCFL γ dx dt (blend (m := mesh (fun _ : Fin n => dx) 1) (eulerModel γ)
      (3/4) u (1/4) (eulerStep γ dx dt (eulerStep γ dx dt u)))) (c : Fin n) :
    (decode (eulerRun (ssprk3Tableau 1) γ dx dt u c)).Admissible γ := by
  rw [eulerRun, periodicRun_get]
  exact ssprk3_mem (eulerModel γ) (eulerOps γ) (eulerDomain_convex γ hg) (eulerStep γ dx dt)
    (eulerCFL γ dx dt) (euler_admissible γ dx dt hg hdx hdt) u hu s0 s1 s2 c

end CFDLean.Exec.FV.Contracts
