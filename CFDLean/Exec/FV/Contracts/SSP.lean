import CFDLean.Exec.FV.Contracts.Euler
import CFDLean.Exec.FV.Contracts.Blocks.Tableau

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
  let mix := blend (m := mesh (fun _ : Fin n => (1 : ℝ)) 1) model
  exact Blocks.runTableau_preserves _ Blocks.ssprk2_timeContract (fun _ _ _ => ())
    (fun _ _ _ => E) (fun _ => mix) (fun v => ∀ i, v i ∈ K) (fun _ _ _ => safe) () () u hu
    (fun _ _ _ v hv hs => forward v hv hs)
    (fun _ _ _ _ _ ha hb hs hl hr => blend_mem model ops convex ha hb hs hl hr)
    (Blocks.ssprk2_stageSafety E mix safe u s0 s1) c

theorem ssprk3_mem (u : Fin n → S) (hu : ∀ i, u i ∈ K) (s0 : safe u) (s1 : safe (E u))
    (s2 : safe (blend (m := mesh (fun _ : Fin n => (1 : ℝ)) 1) model (3/4) u (1/4) (E (E u)))) (c : Fin n) :
    runTableau (M := Id) (ssprk3Tableau (1 : ℝ)) (T := Unit) (fun _ _ _ => ())
      (fun _ _ _ => E) (fun _ => blend (m := mesh (fun _ : Fin n => (1 : ℝ)) 1) model) () () u c ∈ K := by
  let mix := blend (m := mesh (fun _ : Fin n => (1 : ℝ)) 1) model
  exact Blocks.runTableau_preserves _ Blocks.ssprk3_timeContract (fun _ _ _ => ())
    (fun _ _ _ => E) (fun _ => mix) (fun v => ∀ i, v i ∈ K) (fun _ _ _ => safe) () () u hu
    (fun _ _ _ v hv hs => forward v hv hs)
    (fun _ _ _ _ _ ha hb hs hl hr => blend_mem model ops convex ha hb hs hl hr)
    (Blocks.ssprk3_stageSafety E mix safe u s0 s1 s2) c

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
