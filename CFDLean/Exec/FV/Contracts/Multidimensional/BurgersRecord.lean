import CFDLean.Exec.FV.Contracts.Multidimensional.BurgersChecker

/-! Validated slot budgets and prefix propagation for the Cartesian Burgers certificate. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open Lean CFDLean.Exec.E1.Interval
open Mesh2D (Values)
open scoped CFDLean.Exec.E1.Interval

variable {p n : Nat}

structure ObservedStep where
  timestep : Float
  slots : Values (Array Float) 6
  branches : Values Json 3

structure CheckedBurgersStep (p n : Nat) where
  dt : ℚ
  enclosure : Values (Eval p) (n * n)
  reports : Array SlotBounds

def squareCellVolume (n : Nat) : ℚ := (1 : ℚ) / (n * n)

private theorem values_array_related {u : Values (Eval p) n} {v : Values ℝ n}
    (h : RelatedValues Eval.Fits u v) : EvalArray u.toArray v.toArray := by
  refine ⟨by simp, ?_⟩
  intro i hu hv
  have hi : i < n := by simpa using hu
  simpa only [Fin.getElem_fin, Vector.getElem_toArray] using h ⟨i, hi⟩

private def checkBurgersBranches (method : CartesianBurgers.Reconstruction) (observed : Values Json 3)
    (shadow : Values (Values (Eval p) (n * n)) 6) : Except Refusal Unit := do
  let inputSlots : Values (Fin 6) 3 := #v[0, 1, 3]
  for visit in List.finRange 3 do
    let report := observed[visit]
    match method with
    | .firstOrder => unless report.isNull do throw .branchMismatch
    | .weno => unless report == toJson "all-weno-points-used" do throw .branchMismatch
    | .vanLeer =>
      let signs : Array Bool ← (fromJson? report).mapError fun _ => .branchMismatch
      let u := shadow[inputSlots[visit]]
      let sign (f : Fin (2 * (n * n))) :=
        let c := (PeriodicMesh2D.faceIndex n).symm f
        let owner := PeriodicMesh2D.cellIndex n c.2
        let (before, after) := Reconstruction2D.directionalNeighbors owner f
        ScalarSign.isPos ((u[owner] - u[before]) * (u[after] - u[owner]))
      unless signs == Array.ofFn sign do throw .branchMismatch

def certifyBurgersStep (p : Nat) (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction) (epsilon : ℚ)
    (u : Values (Eval p) (n * n)) (obs : ObservedStep) : Except Refusal (CheckedBurgersStep p n) := do
  let dt ← (decode obs.timestep).mapError .interval
  unless 0 < dt do throw (.interval .invalidParameters)
  let enclosures ← intervalBurgersStages p h method (constant p epsilon) (constant p dt) u
  checkBurgersBranches method obs.branches enclosures
  let reports ← auditEvery fun i => certifySlot (squareCellVolume n) obs.slots[i] enclosures[i].toArray
  return ⟨dt, enclosures[5], reports⟩

abbrev SlotSound (volume : ℚ) (observed : Array Float) (real : Array ℝ) (report : SlotBounds) : Prop :=
  HighOrderBinary64.SoundBound volume budgets observed real ⟨report.width, report.weightedL1⟩ ∧
  ∃ (values : Array ℚ) (size : values.size = real.size),
    ArrayRel (fun w q => E1.value w = some q) observed values ∧
    (∀ i : Fin values.size,
      |(values[i] : ℝ) - real[i.val]'(size ▸ i.isLt)| ≤ (report.componentError : ℝ)) ∧
    report.componentError ≤ componentLimit

/-- Each accepted output encloses the same-step real profile and all six certified slots. -/
theorem certifyBurgersStep_sound (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction) (epsilon : ℚ)
    {u : Values (Eval p) (n * n)} {v : Values ℝ (n * n)} (states : RelatedValues Eval.Fits u v)
    {obs : ObservedStep} {out : CheckedBurgersStep p n}
    (accepted : certifyBurgersStep p h method epsilon u obs = .ok out) :
    let exactSlots := stages (realBurgersForward h method (epsilon : ℝ) (out.dt : ℝ)) vectorBlend v
    E1.value obs.timestep = some out.dt ∧ 0 < out.dt ∧
    RelatedValues Eval.Fits out.enclosure exactSlots[5] ∧
    ∀ i : Fin 6, ∃ bound, out.reports[i.val]? = some bound ∧
      SlotSound (squareCellVolume n) obs.slots[i] exactSlots[i].toArray bound := by
  unfold certifyBurgersStep at accepted
  cases hd : decode obs.timestep with
  | error msg => simp [hd, Except.mapError, bind, Except.bind] at accepted
  | ok dt =>
    by_cases time : 0 < dt
    · simp only [hd, Except.mapError, bind, Except.bind, time, pure, Except.pure] at accepted
      cases eval : intervalBurgersStages p h method (constant p epsilon) (constant p dt) u with
      | error msg => simp [eval] at accepted
      | ok slots =>
        cases branch : checkBurgersBranches method obs.branches slots with
        | error msg => simp [eval, branch] at accepted
        | ok bound =>
          cases checked : auditEvery (fun i : Fin 6 =>
            certifySlot (squareCellVolume n) obs.slots[i] slots[i].toArray) with
          | error msg =>
            simp only [eval, branch, Fin.getElem_fin] at accepted
            simp only [Fin.getElem_fin] at checked
            rw [checked] at accepted
            cases accepted
          | ok reports =>
            simp only [eval, branch, Fin.getElem_fin] at accepted
            have checkedSlots := checked
            simp only [Fin.getElem_fin] at checkedSlots
            rw [checkedSlots] at accepted
            change Except.ok (⟨dt, slots[5], reports⟩ : CheckedBurgersStep p n) = .ok out at accepted
            cases accepted
            have allSlots := intervalBurgersStages_sound h method (constant_fits p epsilon) (constant_fits p dt) states eval
            refine ⟨decode_sound hd, time, allSlots 5, ?_⟩
            intro i
            have map := mapM_sound checked
            have hi : i.val < (Array.ofFn fun j : Fin 6 =>
                certifySlot (squareCellVolume n) obs.slots[j] slots[j].toArray).size := by simp
            have hr : i.val < reports.size := map.size_eq ▸ hi
            refine ⟨reports[i.val], by simp [hr], ?_⟩
            have good := map.cell i.val hi hr
            simp only [id_eq, Array.getElem_ofFn] at good
            exact certifySlot_sound (by unfold squareCellVolume; positivity) (values_array_related (allSlots i)) good
    · simp [hd, time, Except.mapError, bind, Except.bind, throw] at accepted

structure BurgersPrefixes (p n : Nat) where
  enclosure : Values (Eval p) (n * n)
  reports : List (ℚ × Array SlotBounds)

def certifyBurgersPrefixes (p : Nat) (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction) (epsilon : ℚ) :
    Values (Eval p) (n * n) → List ObservedStep → Except Refusal (BurgersPrefixes p n)
  | u, [] => .ok ⟨u, []⟩
  | u, obs :: rest => do
    let current ← certifyBurgersStep p h method epsilon u obs
    let following ← certifyBurgersPrefixes p h method epsilon current.enclosure rest
    return ⟨following.enclosure, (current.dt, current.reports) :: following.reports⟩

noncomputable def burgersPrefix (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction) (epsilon : ℚ) :
    Values ℝ (n * n) → List ℚ → Values ℝ (n * n)
  | u, [] => u
  | u, dt :: rest =>
    let current := (stages (realBurgersForward h method (epsilon : ℝ) (dt : ℝ)) vectorBlend u)[5]
    burgersPrefix h method epsilon current rest

/-- Every saved prefix carries a sound bound for the input and all five tableau outputs. -/
noncomputable def burgersPrefixSlots (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction) (epsilon : ℚ) :
    Values ℝ (n * n) → List ObservedStep → List (ℚ × Array SlotBounds) → Prop
  | _, [], [] => True
  | u, obs :: rest, (dt, bounds) :: reports =>
    let exactSlots := stages (realBurgersForward h method (epsilon : ℝ) (dt : ℝ)) vectorBlend u
    (∀ i : Fin 6, ∃ bound, bounds[i.val]? = some bound ∧
      SlotSound (squareCellVolume n) obs.slots[i] exactSlots[i].toArray bound) ∧
    burgersPrefixSlots h method epsilon exactSlots[5] rest reports
  | _, _, _ => False

/-- The prefix fold deliberately uses the exact values of the consumed timestep words. -/
theorem certifyBurgersPrefixes_sound (h : 2 ≤ n) (method : CartesianBurgers.Reconstruction) (epsilon : ℚ)
    {u : Values (Eval p) (n * n)} {v : Values ℝ (n * n)} (states : RelatedValues Eval.Fits u v)
    {observations : List ObservedStep} {out : BurgersPrefixes p n}
    (accepted : certifyBurgersPrefixes p h method epsilon u observations = .ok out) :
    List.Forall₂ (fun observed report => E1.value observed.timestep = some report.1 ∧ 0 < report.1)
      observations out.reports ∧
    RelatedValues Eval.Fits out.enclosure (burgersPrefix h method epsilon v (out.reports.map Prod.fst)) ∧
    burgersPrefixSlots h method epsilon v observations out.reports := by
  induction observations generalizing u v out with
  | nil =>
    cases accepted
    exact ⟨List.Forall₂.nil, states, trivial⟩
  | cons obs rest ih =>
    cases checked : certifyBurgersStep p h method epsilon u obs with
    | error msg => simp [certifyBurgersPrefixes, checked, bind, Except.bind] at accepted
    | ok current =>
      cases following : certifyBurgersPrefixes p h method epsilon current.enclosure rest with
      | error msg => simp [certifyBurgersPrefixes, checked, following, bind, Except.bind] at accepted
      | ok tail =>
        simp only [certifyBurgersPrefixes, checked, following, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at accepted
        cases accepted
        obtain ⟨word, time, held, slots⟩ := certifyBurgersStep_sound h method epsilon states checked
        have rest := ih held following
        exact ⟨rest.1.cons ⟨word, time⟩, rest.2.1, slots, rest.2.2⟩

end CFDLean.Exec.FV.Contracts.Multidimensional
