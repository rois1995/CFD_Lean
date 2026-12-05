import CFDLean.Exec.FV.PeriodicRefinement
import CFDLean.Exec.FV.Tableau
import CFDLean.Exec.RealScalar
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.LinearMap.Basic

namespace CFDLean.Exec.FV.Periodic1D

open scoped BigOperators

variable {S : Type} {n : Nat} [AddCommGroup S] [Module ℝ S]
variable (width : Fin n → ℝ) (model : Model ℝ (mesh width 1).Area S)

theorem weightedState_advanceFV (hZero : model.zero = 0) (hAdd : model.add = (· + ·))
    (hSub : model.sub = (· - ·)) (hScale : model.scale = (· • ·))
    (positive : ∀ c, 0 < width c) (transfer : ℝ → (Fin n → S) → Fin n → S)
    (time dt : ℝ) (u : Fin n → S) :
    ∑ c, width c • advanceFV model
      (fvOperator model 1 fun t v => scatter (m := mesh width 1) model
        (cellIndex width 1) (transfer t v)) time dt u c = ∑ c, width c • u c := by
  have cancelVolume (c : Fin n) : width c * (dt / width c) = dt := by
    rw [mul_comm (width c), div_mul_cancel₀ dt (ne_of_gt (positive c))]
  simp only [advanceFV, fvOperator, hSub, hScale, smul_sub, smul_smul, mesh,
    cancelVolume, Finset.sum_sub_distrib, ← Finset.smul_sum,
    sum_scatter width 1 model hZero hAdd hSub, smul_zero, sub_zero]

theorem weightedAmount_advanceFV (hZero : model.zero = 0) (hAdd : model.add = (· + ·))
    (hSub : model.sub = (· - ·)) (hScale : model.scale = (· • ·))
    (positive : ∀ c, 0 < width c) (transfer : ℝ → (Fin n → S) → Fin n → S)
    (observe : S →ₗ[ℝ] ℝ) (time dt : ℝ) (u : Fin n → S) :
    ∑ c, width c * observe (advanceFV model
      (fvOperator model 1 fun t v => scatter (m := mesh width 1) model
        (cellIndex width 1) (transfer t v)) time dt u c) = ∑ c, width c * observe (u c) := by
  simpa only [map_sum, LinearMap.map_smul, smul_eq_mul] using congrArg observe
    (weightedState_advanceFV width model hZero hAdd hSub hScale positive transfer time dt u)

theorem weightedAmount_blend (hAdd : model.add = (· + ·)) (hScale : model.scale = (· • ·))
    (observe : S →ₗ[ℝ] ℝ) (a b : ℝ) (u v : Fin n → S) :
    ∑ c, width c * observe (blend model a u b v c) =
      a * (∑ c, width c * observe (u c)) + b * (∑ c, width c * observe (v c)) := by
  simp only [blend, hAdd, hScale, map_add, LinearMap.map_smul, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro c _ <;> ac_rfl

theorem advanceFV_constant (hZero : model.zero = 0) (hAdd : model.add = (· + ·))
    (hSub : model.sub = (· - ·)) (hScale : model.scale = (· • ·))
    (trace : (Fin n → S) → (mesh width 1).Incidence → S) (flux : NumericalTransfer ℝ S)
    (time dt : ℝ) (state : S) (constantTrace : ∀ i, trace (fun _ => state) i = state) :
    advanceFV model (fvOperator model 1 fun t u => fvResidual (m := mesh width 1) model
      (cellIndex width 1) trace flux (fun _ _ tag _ => nomatch tag) t u) time dt (fun _ => state) =
        fun _ => state := by
  funext c
  simp only [advanceFV, fvOperator, fvResidual, Internal.assemble,
    scatter_eq_gather width 1 model hZero hAdd hSub, gather_apply, transfers, facePair,
    mesh, constantTrace, hSub, hScale, sub_self, smul_zero, sub_zero]

theorem weightedAmount_ssprk2 (hAdd : model.add = (· + ·)) (hScale : model.scale = (· • ·))
    (observe : S →ₗ[ℝ] ℝ) (fe : (Fin n → S) → Fin n → S)
    (preserves : ∀ u, ∑ c, width c * observe (fe u c) = ∑ c, width c * observe (u c))
    (u : Fin n → S) :
    ∑ c, width c * observe (runTableau (M := Id) (ssprk2Tableau (1 : ℝ))
      (T := Unit) (fun _ _ _ => ()) (fun _ _ _ => fe) (fun _ => blend model) () () u c) =
      ∑ c, width c * observe (u c) := by
  rw [ssprk2Tableau_autonomous, weightedAmount_blend width model hAdd hScale, preserves, preserves]
  change (1 / 2) * (∑ c, width c * observe (u c)) + (1 / 2) * (∑ c, width c * observe (u c)) = _
  ring

theorem weightedAmount_ssprk3 (hAdd : model.add = (· + ·)) (hScale : model.scale = (· • ·))
    (observe : S →ₗ[ℝ] ℝ) (fe : (Fin n → S) → Fin n → S)
    (preserves : ∀ u, ∑ c, width c * observe (fe u c) = ∑ c, width c * observe (u c))
    (u : Fin n → S) :
    ∑ c, width c * observe (runTableau (M := Id) (ssprk3Tableau (1 : ℝ))
      (T := Unit) (fun _ _ _ => ()) (fun _ _ _ => fe) (fun _ => blend model) () () u c) =
      ∑ c, width c * observe (u c) := by
  rw [ssprk3Tableau_autonomous, weightedAmount_blend width model hAdd hScale, preserves,
    weightedAmount_blend width model hAdd hScale, preserves, preserves]
  change (1 / 3) * (∑ c, width c * observe (u c)) + (2 / 3) *
    ((3 / 4) * (∑ c, width c * observe (u c)) + (1 / 4) * (∑ c, width c * observe (u c))) = _
  ring

private theorem blend_fixedPoint (hAdd : model.add = (· + ·)) (hScale : model.scale = (· • ·))
    {a b : ℝ} (weights : a + b = 1) (u : Fin n → S) : blend model a u b u = u := by
  funext c
  simp [blend, hAdd, hScale, ← add_smul, weights]

theorem ssprk2_fixedPoint (hAdd : model.add = (· + ·)) (hScale : model.scale = (· • ·))
    (fe : (Fin n → S) → Fin n → S) (u : Fin n → S) (fixed : fe u = u) :
    runTableau (M := Id) (ssprk2Tableau (1 : ℝ)) (T := Unit) (fun _ _ _ => ())
      (fun _ _ _ => fe) (fun _ => blend model) () () u = u := by
  simp only [ssprk2Tableau_autonomous, fixed]
  exact blend_fixedPoint width model hAdd hScale (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num) u

theorem ssprk3_fixedPoint (hAdd : model.add = (· + ·)) (hScale : model.scale = (· • ·))
    (fe : (Fin n → S) → Fin n → S) (u : Fin n → S) (fixed : fe u = u) :
    runTableau (M := Id) (ssprk3Tableau (1 : ℝ)) (T := Unit) (fun _ _ _ => ())
      (fun _ _ _ => fe) (fun _ => blend model) () () u = u := by
  have stage := blend_fixedPoint width model hAdd hScale
    (show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num) u
  simp only [ssprk3Tableau_autonomous, fixed]
  change blend model (1 / 3) u (2 / 3) (fe (blend model (3 / 4) u (1 / 4) u)) = u
  rw [stage, fixed]
  exact blend_fixedPoint width model hAdd hScale (show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num) u

omit [Module ℝ S] in
theorem residual_relabel {T : Type} {size : Nat} (otherWidth : Fin size → ℝ)
    (rename : Fin n ≃ Fin size) (sameNext : ∀ c, rename (nextIdx c) = nextIdx (rename c))
    (samePrev : ∀ c, rename (prevIdx c) = prevIdx (rename c))
    (hZero : model.zero = 0) (hAdd : model.add = (· + ·)) (hSub : model.sub = (· - ·))
    (trace : (Fin n → S) → (mesh width 1).Incidence → S)
    (otherTrace : (Fin size → S) → (mesh otherWidth 1).Incidence → S)
    (flux : NumericalTransfer ℝ S) (time : T) (u : Fin n → S) (other : Fin size → S)
    (sameTrace : ∀ c side, trace u (c, side) = otherTrace other (rename c, side)) (c : Fin n) :
    fvResidual (m := mesh width 1) model (cellIndex width 1) trace flux
      (fun _ _ tag _ => nomatch tag) time u c =
    fvResidual (m := mesh otherWidth 1) model (cellIndex otherWidth 1) otherTrace flux
      (fun _ _ tag _ => nomatch tag) time other (rename c) := by
  simp only [fvResidual, Internal.assemble,
    scatter_eq_gather width 1 model hZero hAdd hSub,
    scatter_eq_gather otherWidth 1 model hZero hAdd hSub, gather_apply, transfers,
    facePair, mesh, ← samePrev, ← sameNext, ← sameTrace]

omit [Module ℝ S] in
theorem advanceFV_relabel {size : Nat} (otherWidth : Fin size → ℝ)
    (rename : Fin n ≃ Fin size) (sameNext : ∀ c, rename (nextIdx c) = nextIdx (rename c))
    (samePrev : ∀ c, rename (prevIdx c) = prevIdx (rename c))
    (sameWidth : ∀ c, width c = otherWidth (rename c))
    (hZero : model.zero = 0) (hAdd : model.add = (· + ·)) (hSub : model.sub = (· - ·))
    (trace : (Fin n → S) → (mesh width 1).Incidence → S)
    (otherTrace : (Fin size → S) → (mesh otherWidth 1).Incidence → S)
    (flux : NumericalTransfer ℝ S) (time dt : ℝ) (u : Fin n → S) (other : Fin size → S)
    (sameState : ∀ c, u c = other (rename c))
    (sameTrace : ∀ c side, trace u (c, side) = otherTrace other (rename c, side)) (c : Fin n) :
    advanceFV model (fvOperator model 1 fun t v => fvResidual (m := mesh width 1) model
      (cellIndex width 1) trace flux (fun _ _ tag _ => nomatch tag) t v) time dt u c =
    advanceFV (m := mesh otherWidth 1) model (fvOperator (m := mesh otherWidth 1) model 1 fun t v =>
      fvResidual (m := mesh otherWidth 1) model
      (cellIndex otherWidth 1) otherTrace flux (fun _ _ tag _ => nomatch tag) t v) time dt other (rename c) := by
  simp only [advanceFV, fvOperator, mesh, sameState c, sameWidth c]
  rw [residual_relabel width model otherWidth rename sameNext samePrev hZero hAdd hSub
    trace otherTrace flux time u other sameTrace c]

theorem advanceFV_refines {R : Type} [AddCommGroup R] [Module ℝ R]
    (hZero : model.zero = 0) (hAdd : model.add = (· + ·)) (hSub : model.sub = (· - ·))
    (hScale : model.scale = (· • ·)) (interpret : S →ₗ[ℝ] R)
    (referenceWidth : Fin n → ℝ) (sameWidth : ∀ c, width c = referenceWidth c)
    (trace : (Fin n → S) → (mesh width 1).Incidence → S) (flux : NumericalTransfer ℝ S)
    (referenceTrace : (Fin n → R) → Fin n × Bool → R) (referenceFlux : R → R → R)
    (time dt : ℝ) (u : Fin n → S)
    (sameTrace : ∀ i, interpret (trace u i) = referenceTrace (interpret ∘ u) i)
    (sameFlux : ∀ l r, interpret (flux 1 l r) = referenceFlux (interpret l) (interpret r))
    (c : Fin n) :
    let referenceTransfer (f : Fin n) := referenceFlux
      (referenceTrace (interpret ∘ u) (f, true)) (referenceTrace (interpret ∘ u) (nextIdx f, false))
    interpret (advanceFV model (fvOperator model 1 fun t v => fvResidual (m := mesh width 1) model
      (cellIndex width 1) trace flux (fun _ _ tag _ => nomatch tag) t v) time dt u c) =
      interpret (u c) - (dt / referenceWidth c) • (referenceTransfer c - referenceTransfer (prevIdx c)) := by
  simp only [advanceFV, fvOperator, fvResidual, Internal.assemble,
    scatter_eq_gather width 1 model hZero hAdd hSub, gather_apply, transfers, facePair,
    mesh, hSub, hScale, map_sub, LinearMap.map_smul, sameWidth, sameFlux, sameTrace]

end CFDLean.Exec.FV.Periodic1D
