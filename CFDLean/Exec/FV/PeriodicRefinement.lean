import CFDLean.Exec.FV.Periodic1D
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel

namespace CFDLean.Exec.FV.Periodic1D

open scoped BigOperators

variable {α S : Type} {n : Nat} [Add α] [Zero α] [AddCommGroup S]
variable (width : Fin n → α) (one : α) (model : Model α (mesh width one).Area S)

omit [AddCommGroup S] in
private theorem getAt {size : Nat} (v : Vector S size) (i : Fin size) :
    v.get i = v[i.val] := rfl

private theorem addFaceAt (hAdd : model.add = (· + ·)) (hSub : model.sub = (· - ·))
    (acc : Vector S (mesh width one).cells.size) (f c : Fin n) (flux : Fin n → S) :
    (Internal.addFace (m := mesh width one) model (cellIndex width one) acc f (flux f)).get
      ((cellIndex width one).slot c) =
    acc.get ((cellIndex width one).slot c) +
      (if f = c then flux f else 0) - (if nextIdx f = c then flux f else 0) := by
  simp only [getAt, Internal.addFace, Internal.updateIncidentCells, mesh, cellIndex, Vector.getElem_set, hAdd, hSub]
  by_cases first : f.val = c.val <;> by_cases second : (nextIdx f).val = c.val
  all_goals
    simp only [Fin.ext_iff, first, second, ite_true, ite_false, add_zero, sub_zero, add_sub_cancel_right]

private theorem foldAddFaceAt (hAdd : model.add = (· + ·)) (hSub : model.sub = (· - ·))
    (faces : List (Fin n)) (acc : Vector S (mesh width one).cells.size)
    (flux : Fin n → S) (c : Fin n) :
    (faces.foldl (fun (v : Vector S (mesh width one).cells.size) f =>
      Internal.addFace (m := mesh width one) model (cellIndex width one) v f (flux f)) acc).get
      ((cellIndex width one).slot c) =
    acc.get ((cellIndex width one).slot c) +
      (faces.map fun f => (if f = c then flux f else 0) - (if nextIdx f = c then flux f else 0)).sum := by
  induction faces generalizing acc with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
  | cons f rest ih =>
    rw [List.foldl_cons, ih, addFaceAt width one model hAdd hSub]
    simp only [List.map_cons, List.sum_cons]
    abel

private theorem nextPrev (i : Fin n) : nextIdx (prevIdx i) = i := by
  apply Fin.ext
  have inRange := i.isLt
  simp only [nextIdx, prevIdx]
  rw [Nat.mod_add_mod, show i.val + n - 1 + 1 = i.val + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt inRange]

private theorem prevNext (i : Fin n) : prevIdx (nextIdx i) = i := by
  apply Fin.ext
  have inRange := i.isLt
  simp only [nextIdx, prevIdx]
  rw [Nat.add_sub_assoc (by omega : 1 ≤ n), Nat.mod_add_mod,
    show i.val + 1 + (n - 1) = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt inRange]

theorem scatter_eq_gather (hZero : model.zero = 0) (hAdd : model.add = (· + ·))
    (hSub : model.sub = (· - ·)) (flux : Fin n → S) :
    scatter (m := mesh width one) model (cellIndex width one) flux = gather model.sub flux := by
  funext c
  unfold scatter scatterSlots
  rw [← Array.foldl_toList]
  change (((Array.ofFn (id : Fin n → Fin n)).toList).foldl
    (fun (acc : Vector S (mesh width one).cells.size) f =>
      Internal.addFace (m := mesh width one) model (cellIndex width one) acc f (flux f))
    (Vector.replicate _ model.zero)).get ((cellIndex width one).slot c) = _
  rw [Array.toList_ofFn, foldAddFaceAt width one model hAdd hSub]
  have neighbor (f : Fin n) : nextIdx f = c ↔ f = prevIdx c := by
    constructor
    · intro h
      rw [← h, prevNext]
    · rintro rfl
      exact nextPrev _
  simp [Vector.get, hZero, hSub, List.map_ofFn, List.sum_ofFn, Finset.sum_sub_distrib, neighbor]

/-- Every periodic transfer contributes once to the total with each orientation. -/
theorem sum_scatter (hZero : model.zero = 0) (hAdd : model.add = (· + ·))
    (hSub : model.sub = (· - ·)) (flux : Fin n → S) :
    ∑ c : Fin n, scatter (m := mesh width one) model (cellIndex width one) flux c = 0 := by
  let previous : Fin n ≃ Fin n := ⟨prevIdx, nextIdx, nextPrev, prevNext⟩
  rw [scatter_eq_gather width one model hZero hAdd hSub]
  simp only [gather_apply, hSub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp previous flux).symm

theorem residualProfile_eq_residual {T : Type} (profile : Internal.ArithmeticProfile)
    (hZero : model.zero = 0) (hAdd : model.add = (· + ·)) (hSub : model.sub = (· - ·))
    (trace : (Fin n → S) → (mesh width one).Incidence → S) (flux : NumericalTransfer α S)
    (time : T) (u : Fin n → S) :
    Internal.fvResidualProfile (m := mesh width one) profile model (cellIndex width one) (gather model.sub)
      trace flux (fun _ _ tag _ => nomatch tag) time u =
    fvResidual (m := mesh width one) model (cellIndex width one)
      trace flux (fun _ _ tag _ => nomatch tag) time u := by
  cases profile
  · rfl
  all_goals
    simp only [Internal.fvResidualProfile, fvResidual, Internal.assemble,
      scatter_eq_gather width one model hZero hAdd hSub]

end CFDLean.Exec.FV.Periodic1D

namespace CFDLean.Exec.FV

/-- The order preserved by the executable FV profile implements the reference mass solve over ℝ. -/
theorem advanceFV_eq_advanceFE {S : Type} [AddCommMonoid S] [Module ℝ S] (m : Mesh ℝ)
    (model : Model ℝ m.Area S) (hScale : model.scale = (· • ·))
    (residual : ℝ → CellField m S → CellField m S) (time dt : ℝ) (u : CellField m S) :
    advanceFV model (fvOperator model 1 residual) time dt u =
      advanceFE (fvOperator model 1 residual) (fun a v c => model.scale a (v c))
        (fun a b c => model.sub (a c) (b c)) time dt u := by
  funext c
  simp [advanceFV, advanceFE, fvOperator, hScale, div_eq_mul_inv, smul_smul]

end CFDLean.Exec.FV
