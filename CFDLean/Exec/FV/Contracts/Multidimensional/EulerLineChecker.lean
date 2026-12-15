import CFDLean.Exec.FV.Contracts.Multidimensional.EulerLineAudit

/-! MD64 Euler line stages with unconditional checks of the states actually consumed. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.FV1D CFDLean.Exec.E1.Interval
open Mesh2D (Values)

variable {p : Nat}

def eulerLineRate {α : Type} [Scalar α] [∀ k, OfNat α k] (dx gamma : α) (sqrt : α → α)
    {n : Nat} (pairs : Values (EulerState α × EulerState α) n) (i : Fin n) : α :=
  let model := euler 1 Scalar.two gamma Scalar.abs sqrt Scalar.max
  model.speed (pairs.get i).2 (pairs.get (nextIdx i)).1 / dx

def eulerLineLimiterChecks (method : EulerLineMethod) (dx : Eval p) (u : Array (EulerState (Eval p))) :
    Except Refusal (Array (Array Unit)) :=
  if method = .vanLeer then
    auditEvery fun i : Fin u.size => auditEvery fun k => (eulerLineLimiterAudit dx u i k).mapError .interval
  else .ok #[]

private theorem eulerLineLimiterChecks_sound {method : EulerLineMethod} {dx : Eval p}
    {u : Array (EulerState (Eval p))} {out} (held : eulerLineLimiterChecks method dx u = .ok out) :
    method = .vanLeer → ∀ i k, eulerLineLimiterAudit dx u i k = .ok () := by
  intro chosen i k
  subst method
  simp only [eulerLineLimiterChecks] at held
  obtain ⟨col, good⟩ := auditEvery_sound held i
  obtain ⟨⟨⟩, sign⟩ := auditEvery_sound good k
  cases h : eulerLineLimiterAudit dx u i k with
  | ok r => cases r; rfl
  | error msg => simp [h, Except.mapError] at sign

/-- Cache the component values before additional fluxes or a later tableau slot read them. -/
def materializeEulerArray {α : Type} (u : Array (EulerState α)) : Array (EulerState α) :=
  let packed := u.map fun q => (#v[q 0, q 1, q 2] : _root_.Vector α 3)
  packed.map fun q k => q[k]

theorem materializeEulerArray_eq {α : Type} (u : Array (EulerState α)) : materializeEulerArray u = u := by
  apply Array.ext
  · simp [materializeEulerArray]
  intro i hi hj
  unfold materializeEulerArray at hi ⊢
  simp only [Array.getElem_map]
  funext k
  fin_cases k <;> rfl

noncomputable def realEulerLineForward (method : EulerLineMethod) (dx gamma epsilon dt : ℝ)
    (u : Array (EulerState ℝ)) : Array (EulerState ℝ) :=
  eulerLineForward method dx gamma epsilon Real.sqrt (realEulerValid gamma) dt u

def intervalEulerLineForward (method : EulerLineMethod) (dx gamma epsilon dt : Eval p)
    (u : Array (EulerState (Eval p))) : Except Refusal (Array (EulerState (Eval p))) := do
  let _ ← u.mapM (auditEulerMargins gamma)
  let _ ← eulerLineLimiterChecks method dx u
  let raw := eulerLineRawPairs method dx epsilon u
  let _ ← auditEulerLinePairs gamma raw
  let used := eulerLineSelect (intervalEulerValid gamma) u raw
  let _ ← auditEulerLineUsed gamma used
  let _ ← cflChecks dt (Vector.ofFn (eulerLineRate dx gamma evalSqrt used))
  return materializeEulerArray (eulerLineFromPairs method dx gamma evalSqrt dt u used)

abbrev HasEulerMargins (gamma : ℝ) (u : EulerState ℝ) : Prop :=
  (eulerMargin : ℝ) ≤ u 0 ∧ (eulerMargin : ℝ) ≤ pressure 1 Scalar.two gamma u

/-- Each accepted forward evaluation encloses the ordinary step, its admissible inputs
and selected traces, and the CFL rate of each used face. -/
theorem intervalEulerLineForward_sound (method : EulerLineMethod)
    {dx gamma epsilon dt : Eval p} {width g regularization step : ℝ}
    (hdx : dx.Fits width) (hg : gamma.Fits g) (he : epsilon.Fits regularization) (ht : dt.Fits step)
    {u : Array (EulerState (Eval p))} {v : Array (EulerState ℝ)} (held : ArrayRel EulerFits u v)
    {out : Array (EulerState (Eval p))}
    (accepted : intervalEulerLineForward method dx gamma epsilon dt u = .ok out) :
    let used := eulerLineSelect (realEulerValid g) v (eulerLineRawPairs method width regularization v)
    ArrayRel EulerFits out (realEulerLineForward method width g regularization step v) ∧
    ∀ i : Fin v.size,
      HasEulerMargins g v[i] ∧ HasEulerMargins g (used.get i).1 ∧ HasEulerMargins g (used.get i).2 ∧
      step * eulerLineRate width g Real.sqrt used i ≤ 1 / 2 := by
  let raw := eulerLineRawPairs method dx epsilon u
  let used := eulerLineSelect (intervalEulerValid gamma) u raw
  let exact := eulerLineSelect (realEulerValid g) v (eulerLineRawPairs method width regularization v)
  let rate := Vector.ofFn (eulerLineRate dx gamma evalSqrt used)
  change (do
      let _ ← u.mapM (auditEulerMargins gamma)
      let _ ← eulerLineLimiterChecks method dx u
      let _ ← auditEulerLinePairs gamma raw
      let _ ← auditEulerLineUsed gamma used
      let _ ← cflChecks dt rate
      pure (materializeEulerArray (eulerLineFromPairs method dx gamma evalSqrt dt u used))) = .ok out at accepted
  cases hm : u.mapM (auditEulerMargins gamma) with
  | error msg => simp [hm, bind, Except.bind] at accepted
  | ok means =>
    cases hl : eulerLineLimiterChecks method dx u with
    | error msg => simp [hm, hl, bind, Except.bind] at accepted
    | ok signs =>
      cases hp : auditEulerLinePairs gamma raw with
      | error msg => simp [hm, hl, hp, bind, Except.bind] at accepted
      | ok decisions =>
        cases hu : auditEulerLineUsed gamma used with
        | error msg => simp [hm, hl, hp, hu, bind, Except.bind] at accepted
        | ok endpoints =>
          cases hc : cflChecks dt rate with
          | error msg => simp [hm, hl, hp, hu, hc, bind, Except.bind] at accepted
          | ok courants =>
            simp only [hm, hl, hp, hu, hc, bind, Except.bind, pure, Except.pure,
              materializeEulerArray_eq, Except.ok.injEq] at accepted
            subst out
            have traces (i : Fin u.size) :
                let l := used.get i; let r := exact.get (Fin.cast held.size_eq i)
                EulerFits l.1 r.1 ∧ EulerFits l.2 r.2 := by
              obtain ⟨choice, selected⟩ := auditEvery_sound hp i
              have fit := eulerLineRawPairs_fits method hdx he held (eulerLineLimiterChecks_sound hl) i
              have mean : EulerFits u[i] v[Fin.cast held.size_eq i] :=
                held.cell i.val i.isLt (Fin.cast held.size_eq i).isLt
              have pair := auditEulerPair_sound hg mean fit.1 fit.2 selected
              simp only [used, exact, eulerLineSelect, ofFn_get]
              exact pair
            change ArrayRel EulerFits _ (realEulerLineForward _ _ _ _ _ _) ∧ ∀ i : Fin v.size, _
            constructor
            · unfold realEulerLineForward
              rw [← eulerLineFromPairs_eq_profile]
              exact eulerLineFromPairs_fits method hdx hg ht held traces
            · have cfl (i : Fin u.size) : step * eulerLineRate width g Real.sqrt exact (Fin.cast held.size_eq i) ≤ 1 / 2 := by
                apply cflChecks_sound ht _ hc i
                intro j
                have right := (traces (nextIdx j)).1
                rw [eulerLine_cast_next] at right
                have speed := eulerSpeed_fits hg (traces j).2 right
                change (rate.get j).Fits _
                change ((Vector.ofFn (eulerLineRate dx gamma evalSqrt used)).get j).Fits _
                rw [ofFn_get]
                exact Eval.fitsDiv speed hdx
              intro i
              let j := Fin.cast held.size_eq.symm i
              have eq : Fin.cast held.size_eq j = i := by simp [j]
              have mapped := mapM_sound hm
              have inMeans : j.val < means.size := mapped.size_eq ▸ j.isLt
              obtain ⟨⟨⟩, audited⟩ := auditEvery_sound hu j
              change (do
                auditEulerMargins gamma (used.get j).1
                auditEulerMargins gamma (used.get j).2) = .ok () at audited
              have usedMargins (left : Bool) :
                  auditEulerMargins gamma (if left then (used.get j).1 else (used.get j).2) = .ok () := by
                cases hleft : auditEulerMargins gamma (used.get j).1 with
                | error msg =>
                  simp [hleft, bind, Except.bind] at audited
                | ok k =>
                  cases k
                  cases left
                  · simpa [hleft, bind, Except.bind] using audited
                  · simpa using hleft
              have pair := traces j
              have box : HasEulerMargins g v[Fin.cast held.size_eq j] :=
                auditEulerMargins_sound hg (held.cell j.val j.isLt (Fin.cast held.size_eq j).isLt)
                  (mapped.cell j.val j.isLt inMeans)
              change HasEulerMargins g v[i] ∧ HasEulerMargins g (exact.get i).1 ∧
                HasEulerMargins g (exact.get i).2 ∧ step * eulerLineRate width g Real.sqrt exact i ≤ 1 / 2
              simpa only [eq] using And.intro box
                (And.intro (auditEulerMargins_sound hg pair.1 (usedMargins true))
                  (And.intro (auditEulerMargins_sound hg pair.2 (usedMargins false)) (cfl j)))

def intervalEulerLineStages (method : EulerLineMethod) (dx gamma epsilon dt : Eval p)
    (u : Array (EulerState (Eval p))) : Except Refusal (Values (Array (EulerState (Eval p))) 6) :=
  auditedStages (fun _ => intervalEulerLineForward method dx gamma epsilon dt)
    (fun _ a l b r => .ok (materializeEulerArray (eulerBlend a l b r))) u

theorem intervalEulerLineStages_sound (method : EulerLineMethod)
    {dx gamma epsilon dt : Eval p} {width g regularization step : ℝ}
    (hdx : dx.Fits width) (hg : gamma.Fits g) (he : epsilon.Fits regularization) (ht : dt.Fits step)
    {u : Array (EulerState (Eval p))} {v : Array (EulerState ℝ)}
    (held : ArrayRel EulerFits u v) {out : Values (Array (EulerState (Eval p))) 6}
    (accepted : intervalEulerLineStages method dx gamma epsilon dt u = .ok out) (slot : Fin 6) :
    ArrayRel EulerFits out[slot] (stages (realEulerLineForward method width g regularization step) eulerBlend v)[slot] := by
  apply auditedStages_related _ _ (ArrayRel EulerFits) held _ _ accepted slot
  · intro _ _ _ _ fit ok
    exact (intervalEulerLineForward_sound method hdx hg he ht fit ok).1
  · intro _ a b c d left right x y out ha hb hx hy checked
    cases checked
    rw [materializeEulerArray_eq]
    exact conservedEulerBlend_fits ha hb hx hy

end CFDLean.Exec.FV.Contracts.Multidimensional
