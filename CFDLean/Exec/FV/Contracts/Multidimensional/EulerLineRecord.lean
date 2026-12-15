import CFDLean.Exec.FV.Contracts.Multidimensional.EulerLineChecker
import CFDLean.Exec.FV.Contracts.Multidimensional.TrajectoryRecord

/-! Qualify every saved Euler line slot and compose the certificate over native timestep words. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.FV1D CFDLean.Exec.E1.Interval
open Mesh2D (Values)
open scoped CFDLean.Exec.E1.Interval

variable {p : Nat}

private def auditLineSlot (volume : ℚ) (gamma : Eval p)
    (observed : Array Float) (state : Array (EulerState (Eval p))) : Except Refusal SlotBounds := do
  let _ ← state.mapM (auditEulerMargins gamma)
  certifySlot volume observed (packEuler state)

private theorem auditLineSlot_sound {volume : ℚ} (positive : 0 ≤ volume) {gamma : Eval p} {g : ℝ}
    (parameter : gamma.Fits g) {observed : Array Float} {state : Array (EulerState (Eval p))}
    {reference : Array (EulerState ℝ)} (held : ArrayRel EulerFits state reference) {bound : SlotBounds}
    (success : auditLineSlot volume gamma observed state = .ok bound) :
    SlotSound volume observed (packEuler reference) bound ∧
    ∀ i (hi : i < reference.size), HasEulerMargins g reference[i] := by
  cases h : state.mapM (auditEulerMargins gamma) with
  | error msg => simp [auditLineSlot, h, bind, Except.bind] at success
  | ok checked =>
    have bounds : certifySlot volume observed (packEuler state) = .ok bound := by
      simpa only [auditLineSlot, h, bind, Except.bind] using success
    refine ⟨certifySlot_sound positive (packEuler_fits held) bounds, ?_⟩
    intro i hi
    have hs : i < state.size := held.size_eq.symm ▸ hi
    have audit := mapM_sound h
    have hc : i < checked.size := audit.size_eq ▸ hs
    exact auditEulerMargins_sound parameter (held.cell i hs hi) (audit.cell i hs hc)

private def checkEulerLineBranches (method : EulerLineMethod) (dx gamma epsilon : Eval p)
    (observed : Values Lean.Json 3) (shadow : Values (Array (EulerState (Eval p))) 6) : Except Refusal Unit := do
  let inputSlots : Values (Fin 6) 3 := #v[0, 1, 3]
  for visit in List.finRange 3 do
    let u := shadow[inputSlots[visit]]
    unless observed[visit] == eulerLineBranches method dx epsilon (intervalEulerValid gamma) u do throw .branchMismatch

def certifyEulerLineStep (p : Nat) (method : EulerLineMethod) (dx gamma epsilon : ℚ)
    (u : Array (EulerState (Eval p))) (obs : ObservedStep) : Except Refusal (TrajectoryStep (Array (EulerState (Eval p)))) := do
  let dt ← (decode obs.timestep).mapError .interval
  unless 0 < dx && (1 < gamma && 0 < dt) do throw (.interval .invalidParameters)
  let d := constant p dx
  let g := constant p gamma
  let e := constant p epsilon
  let slots ← intervalEulerLineStages method d g e (constant p dt) u
  checkEulerLineBranches method d g e obs.branches slots
  let reports ← auditEvery fun i => auditLineSlot dx g obs.slots[i] slots[i]
  return ⟨dt, slots[5], reports⟩

noncomputable def exactEulerLineSlots (method : EulerLineMethod) (dx gamma epsilon dt : ℚ)
    (u : Array (EulerState ℝ)) : Values (Array (EulerState ℝ)) 6 :=
  stages (realEulerLineForward method dx gamma epsilon dt) eulerBlend u

theorem certifyEulerLineStep_sound (method : EulerLineMethod) (dx gamma epsilon : ℚ)
    {u : Array (EulerState (Eval p))} {v : Array (EulerState ℝ)} (held : ArrayRel EulerFits u v)
    {obs : ObservedStep} {out : TrajectoryStep (Array (EulerState (Eval p)))}
    (accepted : certifyEulerLineStep p method dx gamma epsilon u obs = .ok out) :
    let exact := exactEulerLineSlots method dx gamma epsilon out.dt v
    E1.value obs.timestep = some out.dt ∧ 0 < out.dt ∧
    ArrayRel EulerFits out.enclosure exact[5] ∧
    ∀ i : Fin 6, ∃ bound, out.reports[i.val]? = some bound ∧
      SlotSound dx obs.slots[i] (packEuler exact[i]) bound ∧
      ∀ j (hj : j < exact[i].size), HasEulerMargins (gamma : ℝ) exact[i][j] := by
  cases hdt : decode obs.timestep with
  | error msg => simp [certifyEulerLineStep, hdt, Except.mapError, bind, Except.bind] at accepted
  | ok dt =>
    by_cases parameters : 0 < dx ∧ 1 < gamma ∧ 0 < dt
    · let d := constant p dx
      let g := constant p gamma
      let e := constant p epsilon
      cases hslots : intervalEulerLineStages method d g e (constant p dt) u with
      | error msg =>
        simp [certifyEulerLineStep, hdt, parameters, d, g, e, hslots, Except.mapError, bind, Except.bind] at accepted
      | ok slots =>
        cases hbranches : checkEulerLineBranches method d g e obs.branches slots with
        | error msg =>
          simp [certifyEulerLineStep, hdt, parameters, d, g, e, hslots, hbranches, Except.mapError,
            bind, Except.bind] at accepted
        | ok branch =>
          let checks := auditEvery (fun i : Fin 6 => auditLineSlot dx g obs.slots[i] slots[i])
          have result : (do
              let reports ← checks
              pure (⟨dt, slots[5], reports⟩ : TrajectoryStep (Array (EulerState (Eval p))))) = .ok out := by
            simpa [certifyEulerLineStep, hdt, parameters, d, g, e, hslots, hbranches, checks, Except.mapError,
              bind, Except.bind] using accepted
          cases hchecks : checks with
          | error msg => simp [hchecks, bind, Except.bind] at result
          | ok reports =>
            simp only [hchecks, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at result
            subst out
            have slot := intervalEulerLineStages_sound method (constant_fits p dx) (constant_fits p gamma)
              (constant_fits p epsilon) (constant_fits p dt) held hslots
            refine ⟨decode_sound hdt, parameters.2.2, slot 5, ?_⟩
            intro i
            have audit := mapM_sound hchecks
            have hi : i.val < (Array.ofFn fun j : Fin 6 => auditLineSlot dx g obs.slots[j] slots[j]).size := by simp
            have hr : i.val < reports.size := audit.size_eq ▸ hi
            refine ⟨reports[i.val], by simp [hr], ?_⟩
            have good := audit.cell i.val hi hr
            simp only [id_eq, Array.getElem_ofFn] at good
            exact auditLineSlot_sound parameters.1.le (constant_fits p gamma) (slot i) good
    · simp [certifyEulerLineStep, hdt, parameters, Except.mapError, bind, Except.bind, throw] at accepted

theorem certifyEulerLinePrefixes_sound (method : EulerLineMethod) (dx gamma epsilon : ℚ)
    {u : Array (EulerState (Eval p))} {v : Array (EulerState ℝ)} (held : ArrayRel EulerFits u v)
    {observations : List ObservedStep} {out : TrajectoryReport (Array (EulerState (Eval p)))}
    (accepted : certifyTrajectory (certifyEulerLineStep p method dx gamma epsilon) u observations = .ok out) :
    List.Forall₂ (fun observed report => E1.value observed.timestep = some report.1 ∧ 0 < report.1)
      observations out.reports ∧
    ArrayRel EulerFits out.enclosure
      (exactTrajectory (exactEulerLineSlots method dx gamma epsilon) v (out.reports.map Prod.fst)) ∧
    trajectorySlots dx (exactEulerLineSlots method dx gamma epsilon) packEuler v observations out.reports := by
  apply certifyTrajectory_sound _ _ _ _ (ArrayRel EulerFits) _ held accepted
  intro u v obs out h step
  obtain ⟨word, time, final, slots⟩ := certifyEulerLineStep_sound method dx gamma epsilon h step
  exact ⟨word, time, final, fun i => by
    obtain ⟨report, recorded, bound, _⟩ := slots i
    exact ⟨report, recorded, bound⟩⟩

end CFDLean.Exec.FV.Contracts.Multidimensional
