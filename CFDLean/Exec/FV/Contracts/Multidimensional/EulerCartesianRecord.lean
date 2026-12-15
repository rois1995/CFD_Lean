import CFDLean.Exec.FV.Contracts.Multidimensional.EulerCartesianChecker
import CFDLean.Exec.FV.Contracts.Multidimensional.TrajectoryRecord

/-! Every Cartesian Euler component in every native SSPRK3 prefix has a slot bound. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open Lean CFDLean.Exec.E1.Interval
open Mesh2D (Values)
open CartesianEuler (State)
open scoped CFDLean.Exec.E1.Interval

variable {p n : Nat}

/-- Cell-major order agrees with the four exported solver components. -/
def packEulerCartesian {α : Type} {count : Nat} (u : Values (State α) count) : Array α :=
  Array.ofFn fun i : Fin (count * 4) => (u.get (finProdFinEquiv.symm i).1).get (finProdFinEquiv.symm i).2

theorem packEulerCartesian_fits {count : Nat} {u : Values (State (Eval p)) count} {v : Values (State ℝ) count}
    (held : RelatedValues EulerCartesianFits u v) : EvalArray (packEulerCartesian u) (packEulerCartesian v) := by
  refine ⟨by simp [packEulerCartesian], ?_⟩
  intro i hi hj
  let k : Fin (count * 4) := ⟨i, by simpa only [packEulerCartesian, Array.size_ofFn] using hi⟩
  simp only [packEulerCartesian, Array.getElem_ofFn]
  exact held (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

private def auditCartesianSlot (volume : ℚ) (gamma : Eval p)
    (observed : Array Float) (state : Values (State (Eval p)) (n * n)) : Except Refusal SlotBounds := do
  let _ ← auditEvery fun i => auditEulerCartesianMargins gamma (state.get i)
  certifySlot volume observed (packEulerCartesian state)

private theorem auditCartesianSlot_sound {volume : ℚ} (positive : 0 ≤ volume) {gamma : Eval p} {g : ℝ}
    (parameter : gamma.Fits g) {observed : Array Float} {state : Values (State (Eval p)) (n * n)}
    {reference : Values (State ℝ) (n * n)} (held : RelatedValues EulerCartesianFits state reference) {bound : SlotBounds}
    (success : auditCartesianSlot volume gamma observed state = .ok bound) :
    SlotSound volume observed (packEulerCartesian reference) bound ∧
    ∀ i, HasEulerCartesianMargins g (reference.get i) := by
  cases h : auditEvery (fun i : Fin (n * n) => auditEulerCartesianMargins gamma (state.get i)) with
  | error msg => simp [auditCartesianSlot, h, bind, Except.bind] at success
  | ok checked =>
    have bounds : certifySlot volume observed (packEulerCartesian state) = .ok bound := by
      simpa only [auditCartesianSlot, h, bind, Except.bind] using success
    refine ⟨certifySlot_sound positive (packEulerCartesian_fits held) bounds, ?_⟩
    intro i
    obtain ⟨⟨⟩, accepted⟩ := auditEvery_sound h i
    exact auditEulerCartesianMargins_sound parameter (held i) accepted

private def checkEulerCartesianBranches (h : 2 ≤ n) (method : CartesianEuler.Method) (gamma epsilon : Eval p)
    (observed : Values Json 3) (shadow : Values (Values (State (Eval p)) (n * n)) 6) : Except Refusal Unit := do
  if method = .weno then return ()
  let inputSlots : Values (Fin 6) 3 := #v[0, 1, 3]
  let grid := intervalGrid p h
  let t := intervalTopology p n
  let seam := intervalSeam p h
  let m := intervalEulerCartesianModel gamma
  let rule := intervalRule p
  for visit in List.finRange 3 do
    let u := shadow[inputSlots[visit]]
    unless observed[visit] == eulerCartesianBranches grid t seam method m epsilon rule u do throw .branchMismatch

def certifyEulerCartesianStep (p : Nat) (h : 2 ≤ n) (method : CartesianEuler.Method) (gamma epsilon : ℚ)
    (u : Values (State (Eval p)) (n * n)) (obs : ObservedStep) : Except Refusal (TrajectoryStep (Values (State (Eval p)) (n * n))) := do
  let dt ← (decode obs.timestep).mapError .interval
  unless 1 < gamma && 0 < dt do throw (.interval .invalidParameters)
  let g := constant p gamma
  let e := constant p epsilon
  let slots ← intervalEulerCartesianStages h method g e (constant p dt) u (some obs.branches)
  checkEulerCartesianBranches h method g e obs.branches slots
  let reports ← auditEvery fun i => auditCartesianSlot (squareCellVolume n) g obs.slots[i] slots[i]
  return ⟨dt, slots[5], reports⟩

theorem certifyEulerCartesianStep_sound (h : 2 ≤ n) (method : CartesianEuler.Method) (gamma epsilon : ℚ)
    {u : Values (State (Eval p)) (n * n)} {v : Values (State ℝ) (n * n)} (held : RelatedValues EulerCartesianFits u v)
    {obs : ObservedStep} {out : TrajectoryStep (Values (State (Eval p)) (n * n))}
    (accepted : certifyEulerCartesianStep p h method gamma epsilon u obs = .ok out) :
    let exact := realEulerCartesianStages h method (gamma : ℝ) (epsilon : ℝ) (out.dt : ℝ) v
    E1.value obs.timestep = some out.dt ∧ 0 < out.dt ∧
    RelatedValues EulerCartesianFits out.enclosure exact[5] ∧
    ∀ i : Fin 6, ∃ bound, out.reports[i.val]? = some bound ∧
      SlotSound (squareCellVolume n) obs.slots[i] (packEulerCartesian exact[i]) bound ∧
      ∀ j, HasEulerCartesianMargins (gamma : ℝ) (exact[i].get j) := by
  cases hdt : decode obs.timestep with
  | error msg => simp [certifyEulerCartesianStep, hdt, Except.mapError, bind, Except.bind] at accepted
  | ok dt =>
    by_cases parameters : 1 < gamma ∧ 0 < dt
    · let g := constant p gamma
      let e := constant p epsilon
      cases hslots : intervalEulerCartesianStages h method g e (constant p dt) u (some obs.branches) with
      | error msg => simp [certifyEulerCartesianStep, hdt, parameters, g, e, hslots, Except.mapError, bind, Except.bind] at accepted
      | ok slots =>
        cases hbranches : checkEulerCartesianBranches h method g e obs.branches slots with
        | error msg =>
          simp [certifyEulerCartesianStep, hdt, parameters, g, e, hslots, hbranches, Except.mapError, bind, Except.bind]
            at accepted
        | ok branch =>
          let checks := auditEvery (fun i : Fin 6 => auditCartesianSlot (squareCellVolume n) g obs.slots[i] slots[i])
          have result : (do
              let reports ← checks
              pure (⟨dt, slots[5], reports⟩ : TrajectoryStep (Values (State (Eval p)) (n * n)))) = .ok out := by
            simpa [certifyEulerCartesianStep, hdt, parameters, g, e, hslots, hbranches, checks, Except.mapError,
              bind, Except.bind] using accepted
          cases hchecks : checks with
          | error msg => simp [hchecks, bind, Except.bind] at result
          | ok reports =>
            simp only [hchecks, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at result
            subst out
            have slot := intervalEulerCartesianStages_sound h method (constant_fits p gamma)
              (constant_fits p epsilon) (constant_fits p dt) held hslots
            refine ⟨decode_sound hdt, parameters.2, slot 5, ?_⟩
            intro i
            have audit := mapM_sound hchecks
            have hi : i.val < (Array.ofFn fun j : Fin 6 =>
                auditCartesianSlot (squareCellVolume n) g obs.slots[j] slots[j]).size := by simp
            have hr : i.val < reports.size := audit.size_eq ▸ hi
            refine ⟨reports[i.val], by simp [hr], ?_⟩
            have good := audit.cell i.val hi hr
            simp only [id_eq, Array.getElem_ofFn] at good
            exact auditCartesianSlot_sound (by unfold squareCellVolume; positivity) (constant_fits p gamma) (slot i) good
    · simp [certifyEulerCartesianStep, hdt, parameters, Except.mapError, bind, Except.bind, throw] at accepted

theorem certifyEulerCartesianPrefixes_sound (h : 2 ≤ n) (method : CartesianEuler.Method) (gamma epsilon : ℚ)
    {u : Values (State (Eval p)) (n * n)} {v : Values (State ℝ) (n * n)} (held : RelatedValues EulerCartesianFits u v)
    {observations : List ObservedStep} {out : TrajectoryReport (Values (State (Eval p)) (n * n))}
    (accepted : certifyTrajectory (certifyEulerCartesianStep p h method gamma epsilon) u observations = .ok out) :
    let step := fun (dt : ℚ) => realEulerCartesianStages h method (gamma : ℝ) (epsilon : ℝ) (dt : ℝ)
    List.Forall₂ (fun observed report => E1.value observed.timestep = some report.1 ∧ 0 < report.1)
      observations out.reports ∧
    RelatedValues EulerCartesianFits out.enclosure (exactTrajectory step v (out.reports.map Prod.fst)) ∧
    trajectorySlots (squareCellVolume n) step packEulerCartesian v observations out.reports := by
  apply certifyTrajectory_sound _ _ _ _ (RelatedValues EulerCartesianFits) _ held accepted
  intro u v obs out h step
  obtain ⟨word, time, final, slots⟩ := certifyEulerCartesianStep_sound _ method gamma epsilon h step
  exact ⟨word, time, final, fun i => by
    obtain ⟨report, recorded, bound, _⟩ := slots i
    exact ⟨report, recorded, bound⟩⟩

end CFDLean.Exec.FV.Contracts.Multidimensional
