import CFDLean.Exec.EulerTraces
import CFDLean.Exec.FV.Contracts.Euler

noncomputable section
namespace CFDLean.Exec.FV.Contracts

open Periodic1D
variable {n : ℕ}

abbrev uniformEulerPair (γ : ℝ) (u : Fin n → CFDLean.Vector 3) (c : Fin n) :=
  EulerTraces.select γ (u c) (EulerTraces.slope Scalar.minmod (u (prevIdx c)) (u c) (u (nextIdx c)))

abbrev eulerMinmodTrace (γ dx : ℝ) (u : Fin n → CFDLean.Vector 3) (c : Fin n) (side : Bool) :=
  lift (m := mesh (fun _ : Fin n => dx) 1) (eulerModel γ) (conservedComponents ℝ 3)
    (muscl Scalar.minmod) (fun i => #[i]) (cellIndex _ _) (incidenceIndex _ _) u (c, side)

private theorem selected (γ dx : ℝ) (hdx : 0 < dx) (model : Model ℝ ℝ (CFDLean.Vector 3))
    (noMap : model.variableMap = none)
    (test : ∀ q, model.testAdmissible q = true ↔ EulerTraces.admissible γ q)
    (u : Fin n → CFDLean.Vector 3) (c : Fin n) (side : Bool) :
    lift (m := mesh (fun _ : Fin n => dx) 1) model (conservedComponents ℝ 3)
      (muscl Scalar.minmod) (fun i => #[i]) (cellIndex _ _) (incidenceIndex _ _) u (c, side) =
      if side then (uniformEulerPair γ u c).2 else (uniformEulerPair γ u c).1 := by
  rw [lift_pair _ _ _ _ _ _ _ _ _ noMap]
  let s := EulerTraces.slope Scalar.minmod (u (prevIdx c)) (u c) (u (nextIdx c))
  let raw := EulerTraces.raw (u c) s
  have ratio : (2 : ℝ)*dx/(dx+dx) = 1 := by
    rw [div_eq_one_iff_eq (by positivity)]; ring
  let lifted (b : Bool) := fun k : Fin 3 => muscl (width := fun _ : Fin n => dx)
    (unitArea := (1 : ℝ)) Scalar.minmod (fun j => u j k) c (c,b)
  have reconstruct (b : Bool) : lifted b = if b then raw.2 else raw.1 := by
    funext k
    cases b <;> simp [lifted, muscl, Internal.muscl1D, Internal.ArithmeticProfile.unscaledDifferences,
      show (Scalar.two : ℝ) = 2 from rfl, ratio, raw, s, EulerTraces.slope, EulerTraces.raw]
  change (if model.testAdmissible (lifted false) && model.testAdmissible (lifted true)
    then lifted side else u c) = _
  simp only [reconstruct, Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, test]
  change (if _ then _ else _) = if side then
    (if EulerTraces.admissible γ raw.1 ∧ EulerTraces.admissible γ raw.2 then raw else (u c, u c)).2
    else (if EulerTraces.admissible γ raw.1 ∧ EulerTraces.admissible γ raw.2 then raw else (u c, u c)).1
  cases side <;> split <;> simp_all

theorem euler_minmod_selected (γ dx : ℝ) (hdx : 0 < dx) (u : Fin n → CFDLean.Vector 3)
    (c : Fin n) (side : Bool) :
    eulerMinmodTrace γ dx u c side =
      if side then (uniformEulerPair γ u c).2 else (uniformEulerPair γ u c).1 :=
  selected γ dx hdx _ rfl (Instances.euler_testAdmissible γ Real.sqrt) u c side

theorem euler_minmod_profile_pair (γ dx : ℝ) (hdx : 0 < dx) (u : Array (CFDLean.Vector 3))
    (c : Fin u.size) :
    FV1D.eulerCell .minmod 0 (eulerModel γ).testAdmissible (Array.replicate u.size dx) u c =
      uniformEulerPair γ (fun i => u[i]) c := by
  have width : (fun i : Fin u.size => widthAt (Array.replicate u.size dx) i.val) = fun _ => dx := by
    funext i
    rw [widthAt_of_lt _ (by simp)]
    simp
  have side (b : Bool) := FV1D.Compatibility.eulerCell_eqSelectedReconstruction .minmod 0
    (Array.replicate u.size dx) u γ Real.sqrt (eulerModel γ).testAdmissible c b
  simp only at side
  rw [width] at side
  -- Both profiles select width-scaled MUSCL differences, so the two trace kernels reduce identically.
  have common (b : Bool) := (side b).symm.trans (selected γ dx hdx
    (FV1D.Compatibility.eulerProfileModel γ Real.sqrt (eulerModel γ).testAdmissible)
    rfl (Instances.euler_testAdmissible γ Real.sqrt) (fun i => u[i]) c b)
  exact Prod.ext (common false) (common true)

theorem euler_minmod_trace_domain (γ dx : ℝ) (hdx : 0 < dx) (u : Fin n → CFDLean.Vector 3)
    (c : Fin n) (hu : (Euler1D.decode (u c)).Admissible γ) :
    let l := eulerMinmodTrace γ dx u c false
    let r := eulerMinmodTrace γ dx u c true
    (Euler1D.decode l).Admissible γ ∧ (Euler1D.decode r).Admissible γ ∧
      ∀ k, (l k + r k) / 2 = u c k := by
  simp only [euler_minmod_selected γ dx hdx, Bool.false_eq_true, ite_false, ite_true]
  have h := EulerTraces.admissible_pair ((EulerTraces.admissible_iff_m1 γ _).mpr hu)
    (EulerTraces.slope Scalar.minmod (u (prevIdx c)) (u c) (u (nextIdx c)))
  refine ⟨(EulerTraces.admissible_iff_m1 γ _).mp h.1, (EulerTraces.admissible_iff_m1 γ _).mp h.2, ?_⟩
  intro k
  rw [uniformEulerPair, EulerTraces.pair_sum]
  ring

theorem euler_minmod_profile_domain (γ dx : ℝ) (hdx : 0 < dx) (u : Array (CFDLean.Vector 3))
    (c : Fin u.size) (hu : (Euler1D.decode u[c]).Admissible γ) :
    let pair := FV1D.eulerCell .minmod 0 (eulerModel γ).testAdmissible (Array.replicate u.size dx) u c
    (Euler1D.decode pair.1).Admissible γ ∧ (Euler1D.decode pair.2).Admissible γ ∧
      ∀ k, (pair.1 k + pair.2 k) / 2 = u[c] k := by
  simp only [euler_minmod_profile_pair γ dx hdx]
  simpa only [euler_minmod_selected γ dx hdx, Bool.false_eq_true, ite_false, ite_true] using
    euler_minmod_trace_domain γ dx hdx (fun i => u[i]) c hu

end CFDLean.Exec.FV.Contracts
