import CFDLean.Exec.FV.Contracts.Blocks.FirstOrder
import CFDLean.Exec.RealScalar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Invariant domains under the actual pure Shu–Osher interpreter. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

variable {T X : Type}

/-- Every Forward Euler instruction satisfies the guard on the state read from its evaluated prefix. -/
def StageSafety (tab : ShuOsherTableau ℝ) (stageTime : ℝ → T → T → T)
    (forward : FEAction Id (Fin tab.count) T X) (mix : BlendAction Id (Fin tab.count) ℝ X)
    (safe : Fin tab.count → T → T → X → Prop) (time dt : T) (initial : X) : Prop :=
  ∀ label offset input, tab.instruction label = .fe offset input →
    let previous : Vector X (label.val + 1) :=
      runTableau.evaluate tab stageTime forward mix time dt initial label.val label.isLt.le
    safe label (stageTime offset time dt) dt (previous.get input)

/-- In the pure interpreter, each computed slot preserves the invariant, including slot zero. -/
theorem runTableau_preserves (tab : ShuOsherTableau ℝ) (contract : TimeContract tab)
    (stageTime : ℝ → T → T → T)
    (forward : FEAction Id (Fin tab.count) T X) (mix : BlendAction Id (Fin tab.count) ℝ X)
    (P : X → Prop) (safe : Fin tab.count → T → T → X → Prop)
    (time dt : T) (initial : X) (initial_mem : P initial)
    (forward_mem : ∀ label stage dt x, P x → safe label stage dt x → P (forward label stage dt x))
    (mix_mem : ∀ label a l b r, 0 ≤ a → 0 ≤ b → a + b = 1 → P l → P r → P (mix label a l b r))
    (guards : StageSafety tab stageTime forward mix safe time dt initial) :
    P (runTableau tab stageTime forward mix time dt initial) := by
  have slots (count : Nat) (bound : count ≤ tab.count) {x : X}
      (hx : x ∈ Id.run (runTableau.evaluate tab stageTime forward mix time dt initial count bound)) :
      P x := by
    induction count generalizing x with
    | zero =>
      change x ∈ #v[initial] at hx
      rw [Vector.mem_singleton] at hx
      rw [hx]
      exact initial_mem
    | succ k ih =>
      let label : Fin tab.count := ⟨k, bound⟩
      let prior : Vector X (k + 1) :=
        runTableau.evaluate tab stageTime forward mix time dt initial k (Nat.le_of_succ_le bound)
      have prior_mem (i : Fin (k + 1)) : P (prior.get i) := by
        have mem : prior.get i ∈ prior := by
          change prior[i.val] ∈ prior
          exact Vector.getElem_mem i.isLt
        exact ih (Nat.le_of_succ_le bound) mem
      let value : X := match tab.instruction label with
        | .fe offset input => forward label (stageTime offset time dt) dt (prior.get input)
        | .blend a left b right => mix label a (prior.get left) b (prior.get right)
      have value_mem : P value := by
        unfold value
        cases instruction : tab.instruction label with
        | fe offset input =>
          exact forward_mem label (stageTime offset time dt) dt (prior.get input)
            (prior_mem input) (guards label offset input instruction)
        | blend a left b right =>
          have weights := contract.convexBlends label
          rw [instruction] at weights
          exact mix_mem label a (prior.get left) b (prior.get right) weights.1 weights.2.1 weights.2.2
            (prior_mem left) (prior_mem right)
      have pushed : Id.run (runTableau.evaluate tab stageTime forward mix time dt initial (k + 1) bound) =
          prior.push value := by
        simp only [Id.run, runTableau.evaluate, pure, bind, Id.instMonad]
        unfold value
        cases tab.instruction label <;> rfl
      rw [pushed, Vector.mem_push] at hx
      rcases hx with before | rfl
      · exact ih _ before
      · exact value_mem
  let values : Vector X (tab.count + 1) :=
    runTableau.evaluate tab stageTime forward mix time dt initial tab.count (Nat.le_refl _)
  have mem : values.get tab.output ∈ values := by
    change values[tab.output.val] ∈ values
    exact Vector.getElem_mem tab.output.isLt
  exact slots _ (Nat.le_refl _) mem

theorem fe_timeContract : TimeContract (feTableau (α := ℝ)) := by
  constructor
  intro label
  fin_cases label
  trivial

theorem ssprk2_timeContract : TimeContract (ssprk2Tableau (1 : ℝ)) := by
  constructor
  intro label
  fin_cases label
  · trivial
  · trivial
  · change 0 ≤ (1/2 : ℝ) ∧ 0 ≤ (1/2 : ℝ) ∧ (1/2 : ℝ) + 1/2 = 1
    norm_num

theorem ssprk3_timeContract : TimeContract (ssprk3Tableau (1 : ℝ)) := by
  constructor
  intro label
  fin_cases label
  · trivial
  · trivial
  · change 0 ≤ (3/4 : ℝ) ∧ 0 ≤ (1/4 : ℝ) ∧ (3/4 : ℝ) + 1/4 = 1
    norm_num
  · trivial
  · change 0 ≤ (1/3 : ℝ) ∧ 0 ≤ (2/3 : ℝ) ∧ (1/3 : ℝ) + 2/3 = 1
    norm_num

/-- The two autonomous SSPRK2 calls read the initial state and its first step. -/
theorem ssprk2_stageSafety (step : X → X) (mix : ℝ → X → ℝ → X → X)
    (safe : X → Prop) (u : X) (s0 : safe u) (s1 : safe (step u)) :
    StageSafety (ssprk2Tableau (1 : ℝ)) (T := Unit) (fun _ _ _ => ())
      (fun _ _ _ => step) (fun _ => mix) (fun _ _ _ => safe) () () u := by
  intro label
  fin_cases label <;> intro offset input instruction <;> cases instruction
  · exact s0
  · exact s1

/-- The third autonomous SSPRK3 Forward Euler call reads the intermediate convex blend. -/
theorem ssprk3_stageSafety (step : X → X) (mix : ℝ → X → ℝ → X → X)
    (safe : X → Prop) (u : X) (s0 : safe u) (s1 : safe (step u))
    (s2 : safe (mix (3/4) u (1/4) (step (step u)))) :
    StageSafety (ssprk3Tableau (1 : ℝ)) (T := Unit) (fun _ _ _ => ())
      (fun _ _ _ => step) (fun _ => mix) (fun _ _ _ => safe) () () u := by
  intro label
  fin_cases label <;> intro offset input instruction <;> cases instruction
  · exact s0
  · exact s1
  · exact s2

section Path

variable {S : Type} [AddCommGroup S] [Module ℝ S] {m : Mesh ℝ}
variable (model : Model ℝ m.Area S) (components : Components ℝ S)
variable (stencil : m.Cell → Array m.Cell) (cells : CellIndex m) (incidences : IncidenceIndex m)
variable (flux : NumericalTransfer m.Area S) (exterior : ExteriorTrace ℝ m S)

def firstOrderRun (tab : ShuOsherTableau ℝ) (stageTime : ℝ → ℝ → ℝ → ℝ)
    (time dt : ℝ) (initial : CellField m S) : CellField m S :=
  runTableau (M := Id) tab stageTime
    (fun _ => firstOrderStep model components stencil cells incidences flux exterior)
    (fun _ => blend model) time dt initial

/-- At each executed Forward Euler instruction, check the selected view and the local CFL. -/
def FirstOrderStageSafety (rate : m.Area → S → S → ℝ)
    (tab : ShuOsherTableau ℝ) (stageTime : ℝ → ℝ → ℝ → ℝ)
    (time dt : ℝ) (initial : CellField m S) : Prop :=
  StageSafety tab stageTime (fun _ => firstOrderStep model components stencil cells incidences flux exterior)
    (fun _ => blend model) (fun _ stage step u =>
      0 ≤ step ∧ (∀ c, SelectedRoundTripAt model components stencil u c) ∧
      FirstOrderCFL model components stencil cells incidences exterior rate stage step u) time dt initial

/-- Composing the spatial block contracts with a convex tableau preserves every output cell. -/
theorem firstOrderRun_mem [AddCommGroup m.Area] {K : Set S} {rate : m.Area → S → S → ℝ}
    {central : ℝ} (state : ModelContract model K) (transfer : FluxContract model K flux rate central)
    (geometry : MeshContract m) (boundary : BoundaryContract exterior K)
    (tab : ShuOsherTableau ℝ) (contract : TimeContract tab) (stageTime : ℝ → ℝ → ℝ → ℝ)
    (time dt : ℝ) (initial : CellField m S) (old : ∀ c, initial c ∈ K)
    (guards : FirstOrderStageSafety model components stencil cells incidences flux exterior rate
      tab stageTime time dt initial) :
    ∀ c, firstOrderRun model components stencil cells incidences flux exterior tab stageTime time dt initial c ∈ K := by
  unfold firstOrderRun
  refine runTableau_preserves tab contract stageTime _ _ (fun u => ∀ c, u c ∈ K) _ time dt initial old ?_ ?_ guards
  · intro _ stage step u valid safe
    exact firstOrder_mem model components stencil cells incidences flux exterior state transfer geometry boundary
      stage step u safe.1 valid safe.2.1 safe.2.2
  · intro _ a l b r ha hb total hl hr c
    simpa only [blend, state.ops.add, state.ops.scale] using state.convex (hl c) (hr c) ha hb total

end Path

end CFDLean.Exec.FV.Contracts.Blocks
