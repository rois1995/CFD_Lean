import CFDLean.Exec.FV.Contracts.Entropy.FirstOrder
import CFDLean.Entropy.Scalar.SSP

/-! Local balances on the actual first-order SSP states and checks at each FE input. -/

namespace CFDLean.Exec.FV.Contracts.Entropy

open CFDLean.Scalar.FiniteVolume
open CFDLean.Exec.FV1D (TimeIntegrator)
open FV1D.Compatibility
open scoped BigOperators

private theorem representsFirstOrder {n : Nat} (dx dt : ℝ) {a : Array ℝ} {u : Fin n → ℝ}
    (h : Represents a u) :
    Represents (uniformBurgersFirstOrder dx dt a) (burgersEntropyStep (arrayGrid n) dx dt u) := by
  obtain ⟨hs, entries⟩ := h
  subst n
  have eq : u = fun i => a[i] := funext fun i => (entries i).symm
  subst u
  exact ⟨uniformBurgersFirstOrder_size .., firstOrderCell_eq dx dt a⟩

noncomputable def realSchedule {n : Nat} (method : TimeIntegrator) (dx dt : ℝ) (u : Fin n → ℝ) : Fin n → ℝ :=
  let step := burgersEntropyStep (arrayGrid n) dx dt
  match method with
  | .forwardEuler => step u
  | .ssprk2 => Time.SSP.ssprk2 step u
  | .ssprk3 => Time.SSP.ssprk3 step u

private theorem scheduleRepresents {n : Nat} (method : TimeIntegrator) (dx dt : ℝ)
    {a : Array ℝ} {u : Fin n → ℝ} (h : Represents a u) :
    Represents (uniformBurgersSchedule method dx dt a) (realSchedule method dx dt u) := by
  have first := representsFirstOrder dx dt h
  have second := representsFirstOrder dx dt first
  cases method
  · exact first
  · exact axpby_refines (1/2) (1/2) h second
  · exact axpby_refines (1/3) (2/3) h
      (representsFirstOrder dx dt (axpby_refines (3/4) (1/4) h second))

noncomputable def scheduleCell (method : TimeIntegrator) (dx dt : ℝ) (u : Array ℝ) (i : Fin u.size) : ℝ :=
  (uniformBurgersSchedule method dx dt u)[i.val]'(by simp)

theorem scheduleCell_eq (method : TimeIntegrator) (dx dt : ℝ) (u : Array ℝ) (i : Fin u.size) :
    scheduleCell method dx dt u i = realSchedule method dx dt (fun j => u[j]) i :=
  (scheduleRepresents method dx dt (represents_self u)).2 i

noncomputable def scheduleCfl {n : Nat} (method : TimeIntegrator) (dx dt : ℝ) (u : Fin n → ℝ) (i : Fin n) : Prop :=
  let g := arrayGrid n
  let step := burgersEntropyStep g dx dt
  let cfl := fun state => burgersEntropyCfl g dx dt state i
  match method with
  | .forwardEuler => cfl u
  | .ssprk2 => cfl u ∧ cfl (step u)
  | .ssprk3 => cfl u ∧ cfl (step u) ∧ cfl (burgersSSPInput g dx dt u)

noncomputable def scheduleFlux {n : Nat} (method : TimeIntegrator) (dx dt : ℝ) (u : Fin n → ℝ) :
    Fin n → ℝ :=
  match method with
  | .forwardEuler => burgersEntropyFlux (arrayGrid n) u
  | .ssprk2 => burgersSSPRK2EntropyFlux (arrayGrid n) dx dt u
  | .ssprk3 => burgersSSPRK3EntropyFlux (arrayGrid n) dx dt u

theorem schedule_cell_entropy (method : TimeIntegrator) (dx dt : ℝ) (u : Array ℝ) (i : Fin u.size)
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (h : scheduleCfl method dx dt (fun j => u[j]) i) :
    quadraticEntropy (scheduleCell method dx dt u i) - quadraticEntropy u[i] +
      dt / dx * (scheduleFlux method dx dt (fun j => u[j]) i -
        scheduleFlux method dx dt (fun j => u[j]) ((arrayGrid u.size).prev i)) ≤ 0 := by
  rw [scheduleCell_eq]
  cases method
  · exact burgersEntropyStep_cell _ _ _ _ _ hdx hdt h
  · exact burgersSSPRK2_cell _ _ _ _ _ hdx hdt h.1 h.2
  · exact burgersSSPRK3_cell _ _ _ _ _ hdx hdt h.1 h.2.1 h.2.2

theorem ssprk2_cell_entropy (dx dt : ℝ) (u : Array ℝ) (i : Fin u.size)
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (h : scheduleCfl .ssprk2 dx dt (fun j => u[j]) i) :
    quadraticEntropy (scheduleCell .ssprk2 dx dt u i) - quadraticEntropy u[i] +
      dt / dx * (scheduleFlux .ssprk2 dx dt (fun j => u[j]) i -
        scheduleFlux .ssprk2 dx dt (fun j => u[j]) ((arrayGrid u.size).prev i)) ≤ 0 :=
  schedule_cell_entropy .ssprk2 dx dt u i hdx hdt h

theorem ssprk3_cell_entropy (dx dt : ℝ) (u : Array ℝ) (i : Fin u.size)
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (h : scheduleCfl .ssprk3 dx dt (fun j => u[j]) i) :
    quadraticEntropy (scheduleCell .ssprk3 dx dt u i) - quadraticEntropy u[i] +
      dt / dx * (scheduleFlux .ssprk3 dx dt (fun j => u[j]) i -
        scheduleFlux .ssprk3 dx dt (fun j => u[j]) ((arrayGrid u.size).prev i)) ≤ 0 :=
  schedule_cell_entropy .ssprk3 dx dt u i hdx hdt h

theorem ssprk_total_entropy (method : TimeIntegrator) (dx dt : ℝ) (u : Array ℝ)
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (h : ∀ i, scheduleCfl method dx dt (fun j => u[j]) i) :
    dx * (∑ i, quadraticEntropy (scheduleCell method dx dt u i)) ≤
      dx * (∑ i : Fin u.size, quadraticEntropy u[i]) ∧
    dx * (∑ i, scheduleCell method dx dt u i) = dx * (∑ i : Fin u.size, u[i]) := by
  refine ⟨entropy_total_of_cell (arrayGrid u.size) dx (dt / dx) (fun j => u[j])
    (scheduleCell method dx dt u) (scheduleFlux method dx dt (fun j => u[j])) hdx.le
    (fun i => schedule_cell_entropy method dx dt u i hdx hdt (h i)), ?_⟩
  simp only [scheduleCell_eq]
  cases method
  · exact burgersEntropyStep_mass _ _ _ _ hdx.ne'
  · exact burgersSSPRK2_mass _ _ _ _ hdx.ne'
  · exact burgersSSPRK3_mass _ _ _ _ hdx.ne'

inductive FluxRefusal where
  | negativeProductionMargin
  | quadraticRemainder
  deriving Repr, DecidableEq

inductive RefusalReason where
  | invalidWidth
  | negativeTimestep
  | emptyState
  | firstOrderCfl
  | invalidRegularization
  deriving Repr, DecidableEq

structure Refusal where
  slot : Nat
  reason : RefusalReason
  highOrder : Option FluxRefusal
  deriving Repr, DecidableEq

structure CheckedState (α β : Type) where
  values : Array α
  decision : Option β
  deriving Repr, Inhabited

structure CheckedSchedule (α β : Type) where
  result : Array α
  stages : Array (CheckedState α β)
  deriving Repr

def tableau {α : Type} [Scalar α] (method : TimeIntegrator) : FV.ShuOsherTableau α :=
  match method with
  | .forwardEuler => FV.feTableau
  | .ssprk2 => FV.ssprk2Tableau 0
  | .ssprk3 => FV.ssprk3Tableau 0

def checkInputs {α : Type} [Scalar α] [LinearOrder α] (dx dt : α) (u : Array α) : Except Refusal Unit :=
  if dx ≤ 0 then .error ⟨0, .invalidWidth, none⟩
  else if dt < 0 then .error ⟨0, .negativeTimestep, none⟩
  else if u.isEmpty then .error ⟨0, .emptyState, none⟩
  else .ok ()

def checkedEulerAction {α β : Type} {count : Nat}
    (forward : Nat → Array α → Except Refusal (Array α × β))
    (label : Fin count) (state : CheckedState α β) : Except Refusal (CheckedState α β) := do
  let (next, decision) ← forward (label.val + 1) state.values
  return ⟨next, some decision⟩

def checkedBlendAction {α β : Type} [Scalar α]
    (a : α) (left : CheckedState α β) (b : α) (right : CheckedState α β) : CheckedState α β :=
  ⟨axpby a left.values b right.values, none⟩

def evaluateChecked {α β : Type} [Scalar α] (tab : FV.ShuOsherTableau α)
    (forward : Nat → Array α → Except Refusal (Array α × β)) (u : Array α) :
    Except Refusal (_root_.Vector (CheckedState α β) (tab.count + 1)) :=
  FV.runTableau.evaluate (M := Except Refusal) tab (T := Unit) (fun _ _ _ => ())
    (fun label _ _ state => checkedEulerAction forward label state)
    (fun _ a l b r => pure (checkedBlendAction a l b r))
    () () ⟨u, none⟩ tab.count (Nat.le_refl _)

/-- The state and an optional decision of every completed instruction are kept in shared tableau slots. -/
def runCheckedTableau {α β : Type} [Scalar α] [LinearOrder α] (method : TimeIntegrator) (dx dt : α)
    (forward : Nat → Array α → Except Refusal (Array α × β)) (u : Array α) :
    Except Refusal (CheckedSchedule α β) := do
  checkInputs dx dt u
  let tab := tableau (α := α) method
  let frames ← evaluateChecked tab forward u
  return ⟨frames[tab.output].values, frames.toArray⟩

def firstOrderAdmitted {α : Type} [Scalar α] [LinearOrder α] (dx dt : α) (u : Array α) : Bool :=
  let speed (a b : α) := Scalar.max (Scalar.abs a) (Scalar.abs b)
  (List.finRange u.size).all fun i =>
    dt / dx * (speed u[prevIdx i] u[i] + speed u[i] u[nextIdx i]) ≤ Scalar.third

def checkedFirstOrderStage {α : Type} [Scalar α] [LinearOrder α] (dx dt : α) (slot : Nat) (u : Array α) :
    Except Refusal (Array α × Unit) := do
  checkInputs dx dt u
  if firstOrderAdmitted dx dt u then .ok (uniformBurgersFirstOrder dx dt u, ())
  else .error ⟨slot, .firstOrderCfl, none⟩

theorem firstOrderAdmitted_sound (dx dt : ℝ) (u : Array ℝ)
    (accepted : firstOrderAdmitted dx dt u = true) :
    ∀ i, burgersEntropyCfl (arrayGrid u.size) dx dt (fun j => u[j]) i := by
  intro i
  have check := List.all_eq_true.mp accepted i (List.mem_finRange i)
  have certified := of_decide_eq_true check
  exact certified

def checkedFirstOrder {α : Type} [Scalar α] [LinearOrder α] (method : TimeIntegrator) (dx dt : α) (u : Array α) :
    Except Refusal (CheckedSchedule α Unit) :=
  runCheckedTableau method dx dt (checkedFirstOrderStage dx dt) u

end CFDLean.Exec.FV.Contracts.Entropy
