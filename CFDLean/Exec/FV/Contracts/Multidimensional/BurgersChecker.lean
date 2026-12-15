import CFDLean.Exec.FV.Contracts.Multidimensional.BurgersRates
import CFDLean.Exec.FV.Contracts.Multidimensional.Stages
import CFDLean.Exec.PeriodicMUSCLRefinement

/-! Audited stages of the Cartesian Burgers trajectory. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.E1.Interval
open CFDLean.PeriodicMesh2D (cellIndex faceIndex)
open Mesh2D (Values)
open scoped CFDLean.Exec.E1.Interval

variable {p n : Nat}

def intervalGrid (p : Nat) (h : 2 ≤ n) : Mesh2D.Mesh (Eval p) (n * n) (2 * (n * n)) 0 :=
  (Mesh2D.Periodic.generate h (fun k => constant p k) 0).mesh

def intervalTopology (p n : Nat) : Indexed2D.Topology (Eval p) (n * n) (2 * (n * n)) 0 :=
  Periodic2D.generatedTopology n (fun k => constant p k) 0

def intervalSeam (p : Nat) (h : 2 ≤ n) : Mesh2D.Periodic.SeamData (Eval p) n :=
  Mesh2D.Periodic.generateSeam h (fun k => constant p k) 0

private theorem generated_related (p : Nat) (h : 2 ≤ n) :
    GeometryRelation Eval.Fits (intervalGrid p h) (Mesh2D.PeriodicMUSCL.realMesh h 0) :=
  generatedGeometry_related h (fun k => constant p k) (fun k => by
    simpa only [Rat.cast_natCast] using constant_fits p (k : ℚ)) (evalNat_fits 0)

def auditEvery {d : Nat} {ε X : Type} (check : Fin d → Except ε X) : Except ε (Array X) :=
  (Array.ofFn check).mapM id

theorem auditEvery_sound {d : Nat} {ε X : Type} {check : Fin d → Except ε X} {out : Array X}
    (success : auditEvery check = .ok out) (i : Fin d) : ∃ x, check i = .ok x := by
  have mapped := mapM_sound success
  have atInput : i.val < (Array.ofFn check).size := by simp
  have atOutput := mapped.size_eq ▸ atInput
  exact ⟨out[i.val]'atOutput, by
    simpa only [id_eq, Array.getElem_ofFn] using mapped.cell i.val atInput atOutput⟩

private def limiterChecks (u : Values (Eval p) (n * n)) : Except Failure (Array Unit) :=
  auditEvery fun f =>
    let (d, c) := (faceIndex n).symm f
    directionalAudit u.get (cellIndex n c) (faceIndex n (d, c))

private theorem limiterChecks_sound {u : Values (Eval p) (n * n)} {out : Array Unit}
    (checked : limiterChecks u = .ok out) (c : Fin (n * n)) (f : Fin (2 * (n * n))) :
    directionalAudit u.get c f = .ok () := by
  let d := ((faceIndex n).symm f).1
  let k := (cellIndex n).symm c
  obtain ⟨result, got⟩ := auditEvery_sound checked (faceIndex n (d, k))
  cases result
  have same : Reconstruction2D.directionalNeighbors c (faceIndex n (d, k)) =
      Reconstruction2D.directionalNeighbors c f := by
    simp [Reconstruction2D.directionalNeighbors, d]
  simp only [Equiv.symm_apply_apply] at got
  have cell : cellIndex n k = c := (cellIndex n).apply_symm_apply c
  rw [cell] at got
  simpa only [directionalAudit, same] using got

/-- Check each exact local Courant upper bound without the native comparison tolerance. -/
def cflChecks {d : Nat} (dt : Eval p) (rate : Values (Eval p) d) : Except Refusal (Array ℚ) :=
  auditEvery fun i => do
    let box ← (dt * rate[i]).result.mapError .interval
    if box.hi > 1 / 2 then throw .cfl
    return box.hi

theorem cflChecks_sound {d : Nat} {dt : Eval p} {step : ℝ} {rate : Values (Eval p) d} {exactRate : Fin d → ℝ}
    (time : dt.Fits step) (encloses : ∀ i : Fin d, Eval.Fits rate[i] (exactRate i)) {out : Array ℚ}
    (checked : cflChecks dt rate = .ok out) (i : Fin d) :
    step * exactRate i ≤ 1 / 2 := by
  obtain ⟨upper, valid⟩ := auditEvery_sound checked i
  simp only [Fin.getElem_fin] at valid
  have fit := Eval.fitsMul time (encloses i)
  cases interval : (dt * rate[i.val]).result with
  | error msg => simp [interval, Except.mapError, bind, Except.bind] at valid
  | ok box =>
    have bound : box.hi ≤ 1 / 2 := by
      by_contra cap
      have gt : box.hi > 1 / 2 := lt_of_not_ge cap
      simp only [interval, Except.mapError, bind, Except.bind, gt, ite_true] at valid
      cases valid
    have h : box.Contains (step * exactRate i) := by simpa [Eval.Fits, Fin.getElem_fin, interval, Encloses] using fit
    refine h.2.trans ?_
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le.mpr bound : (box.hi : ℝ) ≤ ((1 / 2 : ℚ) : ℝ))

def intervalBurgersRates (p : Nat) (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction) (epsilon : Eval p)
    (u : Values (Eval p) (n * n)) : Values (Eval p) (n * n) :=
  let grid := intervalGrid p h
  let t := intervalTopology p n
  let faces := burgersCoefficients grid t (intervalSeam p h) method epsilon (intervalRule p) u
  let rates := cellRates (Indexed2D.cellIndex grid t) (constant p 2) (Indexed2D.faceValues faces.get Fin.elim0)
  rates.cast (by simp)

noncomputable def realBurgersRates (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction) (epsilon : ℝ)
    (u : Values ℝ (n * n)) : Fin (n * n) → ℝ :=
  let grid := Mesh2D.PeriodicMUSCL.realMesh h 0
  let t := Periodic2D.generatedTopology n (fun k => (k : ℝ)) 0
  let faces := burgersCoefficients grid t (Mesh2D.PeriodicMUSCL.realSeam h 0) method epsilon Blocks.gaussLegendre3 u
  let rates := cellRates (Indexed2D.cellIndex grid t) 2 (Indexed2D.faceValues faces.get Fin.elim0)
  fun i => rates[i.val]'(by simp)

noncomputable def realBurgersForward (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction)
    (epsilon dt : ℝ) (u : Values ℝ (n * n)) : Values ℝ (n * n) :=
  CartesianBurgers.forward (Mesh2D.PeriodicMUSCL.realMesh h 0)
    (Periodic2D.generatedTopology n (fun k => (k : ℝ)) 0) (Mesh2D.PeriodicMUSCL.realSeam h 0)
    method (fun _ => true) epsilon Blocks.gaussLegendre3 dt u

private def limiterAuditFor (method : CartesianBurgers.Reconstruction) (u : Values (Eval p) (n * n)) :
    Except Refusal (Array Unit) :=
  if method = .vanLeer then (limiterChecks u).mapError .interval else .ok #[]

def intervalBurgersForward (p : Nat) (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction)
    (epsilon dt : Eval p) (u : Values (Eval p) (n * n)) : Except Refusal (Values (Eval p) (n * n)) := do
  let _ ← limiterAuditFor method u
  let _ ← cflChecks dt (intervalBurgersRates p h method epsilon u)
  return CartesianBurgers.forward (intervalGrid p h) (intervalTopology p n) (intervalSeam p h)
    method (fun _ => true) epsilon (intervalRule p) dt u

theorem intervalBurgersForward_sound (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction)
    {e dt : Eval p} {epsilon step : ℝ} (he : e.Fits epsilon) (hd : dt.Fits step)
    {u : Values (Eval p) (n * n)} {v : Values ℝ (n * n)} (states : RelatedValues Eval.Fits u v)
    {out : Values (Eval p) (n * n)} (accepted : intervalBurgersForward p h method e dt u = .ok out) :
    RelatedValues Eval.Fits out (realBurgersForward h method epsilon step v) ∧
    ∀ i, step * realBurgersRates h method epsilon v i ≤ 1 / 2 := by
  cases limiterOk : limiterAuditFor method u with
  | error msg => simp [intervalBurgersForward, limiterOk, bind, Except.bind] at accepted
  | ok checks =>
    have bound : ∀ c f, method = .vanLeer → directionalAudit u.get c f = .ok () := by
      intro c f choice
      subst method
      cases checked : limiterChecks u with
      | error msg => simp [limiterAuditFor, checked, Except.mapError] at limiterOk
      | ok checks => exact limiterChecks_sound checked c f
    cases rateOk : cflChecks dt (intervalBurgersRates p h method e u) with
    | error msg => simp [intervalBurgersForward, limiterOk, rateOk, bind, Except.bind] at accepted
    | ok rates =>
      simp only [intervalBurgersForward, limiterOk, rateOk, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at accepted
      cases accepted
      let rt := Periodic2D.generatedTopology n (fun k => (k : ℝ)) 0
      let rs := Mesh2D.PeriodicMUSCL.realSeam h 0
      have spatial := burgersForward_fits (intervalTopology p n) rt (intervalSeam p h) rs
        (generated_related p h) method he hd (intervalRule_related p) states (fun choice c f => bound c f choice)
      refine ⟨spatial, ?_⟩
      have coefficients := burgersCoefficients_fits (intervalTopology p n) rt (intervalSeam p h) rs
        (generated_related p h) method he (intervalRule_related p) states (fun choice c f => bound c f choice)
      apply cflChecks_sound hd _ rateOk
      intro i
      have two : (constant p 2).Fits (2 : ℝ) := by
        simpa only [Rat.cast_ofNat] using constant_fits p 2
      simpa only [intervalBurgersRates, realBurgersRates, Fin.getElem_fin, Vector.getElem_cast] using
        (cellRates_related (intervalTopology p n) rt (generated_related p h) coefficients
          (evalNat_fits 0) two Eval.fitsAdd Eval.fitsMul Eval.fitsDiv i)

def vectorBlend {α : Type} [Scalar α] (a : α) (x : Values α n) (b : α) (y : Values α n) : Values α n :=
  Vector.ofFn fun i => a * x[i] + b * y[i]

theorem vectorBlend_fits {a b : Eval p} {c d : ℝ} (ha : a.Fits c) (hb : b.Fits d)
    {x y : Values (Eval p) n} {r s : Values ℝ n}
    (hx : RelatedValues Eval.Fits x r) (hy : RelatedValues Eval.Fits y s) :
    RelatedValues Eval.Fits (vectorBlend a x b y) (vectorBlend c r d s) := by
  intro i
  simpa only [vectorBlend, Fin.getElem_fin, Vector.getElem_ofFn] using
    Eval.fitsAdd (Eval.fitsMul ha (hx i)) (Eval.fitsMul hb (hy i))

def intervalBurgersStages (p : Nat) (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction)
    (e dt : Eval p) (u : Values (Eval p) (n * n)) : Except Refusal (Values (Values (Eval p) (n * n)) 6) :=
  auditedStages (fun _ => intervalBurgersForward p h method e dt)
    (fun _ a l b r => .ok (vectorBlend a l b r)) u

theorem intervalBurgersStages_sound (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction)
    {e dt : Eval p} {epsilon time : ℝ} (he : e.Fits epsilon) (hd : dt.Fits time)
    {u : Values (Eval p) (n * n)} {v : Values ℝ (n * n)} (states : RelatedValues Eval.Fits u v)
    {out : Values (Values (Eval p) (n * n)) 6}
    (accepted : intervalBurgersStages p h method e dt u = .ok out) (slot : Fin 6) :
    RelatedValues Eval.Fits out[slot] (stages (realBurgersForward h method epsilon time) vectorBlend v)[slot] := by
  apply auditedStages_related _ _ (RelatedValues Eval.Fits) states _ _ accepted slot
  · intro _ _ _ _ fit ok
    exact (intervalBurgersForward_sound h method he hd fit ok).1
  · intro _ a b c d left right x y out ha hb hx hy checked
    cases checked
    exact vectorBlend_fits ha hb hx hy

end CFDLean.Exec.FV.Contracts.Multidimensional
