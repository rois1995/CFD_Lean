import CFDLean.Exec.E1.PropagationChecker
import CFDLean.Exec.FV.IndexedPeriodicFE
import CFDLean.Exec.FV.SSPRK3Slots

namespace CFDLean.Exec.E1.SSPRK3

open CFDLean.Exec CFDLean.Exec.FV1D.Compatibility

structure Budgets where
  e1 : Rat
  e2 : Rat
  r2 : Rat
  e3 : Rat
  r3 : Rat
  deriving Inhabited

structure Step where
  dt : Float
  first : Array Float
  second : Array Float
  blend : Array Float
  third : Array Float
  output : Array Float
  budget : Budgets
  deriving Inhabited

def coefficientWords : Array UInt64 :=
  #[0x3fe8000000000000, 0x3fd0000000000000, 0x3fd5555555555555, 0x3fe5555555555555]

def kernelCoefficientWords : Array UInt64 :=
  #[Scalar.threeQuarters, Scalar.quarter, Scalar.third, Scalar.twoThirds].map Float.toBits

/-- The driver consumes the output of this same observation when E1S is requested. -/
def observe (dx dt : Float) (old : Array Float) (budget : Budgets) : Step :=
  -- The autonomous actions ignore the tableau's time coefficients.
  let slots := FV.ssprk3Slots (0 : Float) (uniformBurgersFirstOrder dx dt) axpby old
  ⟨dt, slots[0], slots[1], slots[2], slots[3], slots[4], budget⟩

private def indexedFirstOrder (dx dt : Float) (old : Array Float) : Array Float :=
  FV.Periodic1D.advanceIndexedArray .uniformBurgers (fun _ : Fin old.size => dx) 0 legacyBurgers
    (FV.scalarComponents Float) FV.firstOrder (fun i => #[i]) Scalar.half 0 dt (fun i => old[i])

private theorem indexedFirstOrder_eq (dx dt : Float) (old : Array Float) :
    indexedFirstOrder dx dt old = uniformBurgersFirstOrder dx dt old := by
  unfold indexedFirstOrder uniformBurgersFirstOrder
  rw [FV.Periodic1D.advanceIndexedArray_eq]

private def observeIndexed (dx dt : Float) (old : Array Float) (budget : Budgets) : Step :=
  let slots := FV.ssprk3Slots (0 : Float) (indexedFirstOrder dx dt) axpby old
  ⟨dt, slots[0], slots[1], slots[2], slots[3], slots[4], budget⟩

/-- Assemble the indexed transfers once per stage in the native restart and SSPRK3 observers. -/
@[csimp] theorem observe_compiled : @observe = @observeIndexed := by
  funext dx dt old budget
  have step : indexedFirstOrder dx dt = uniformBurgersFirstOrder dx dt :=
    funext (indexedFirstOrder_eq dx dt)
  simp only [observe, observeIndexed, step]

theorem observe_output (dx dt : Float) (old : Array Float) (b : Budgets) :
    (observe dx dt old b).output = ssprk3StepArray dx dt old := by
  unfold observe
  rw [← funext (FV1D.Compatibility.eulerStepArray_eqGeneric dx dt)]
  rfl

def localBudget (A : Rat) (b : Budgets) : Rat :=
  (2 / 3) * ((b.e1 + b.e2) / 4 + b.r2 + b.e3) + b.r3 + A / 2^54

def affineOK (n : Nat) (a : Float) (left : Array Float) (b : Float)
    (right out : Array Float) (budget : Rat) : Bool :=
  decide (out.map Float.toBits = (axpby a left b right).map Float.toBits) &&
    match value a, value b, left.mapM value, right.mapM value, out.mapM value with
    | some p, some q, some l, some r, some o =>
      decide (0 ≤ budget ∧ ∀ i : Fin n, |o[i.val]! - (p * l[i.val]! + q * r[i.val]!)| ≤ budget)
    | _, _, _, _, _ => false

def stepOKWith (stageOK : Float → Float → Array Float → Array Float → ℚ → Bool)
    (dx : Float) (x A : Rat) (n : Nat) (old : Array Float) (s : Step) : Bool :=
  (value s.dt).any (fun t => decide (0 ≤ t ∧ 4 * A * t ≤ x)) &&
  Propagation.stateOK A n s.first &&
  Propagation.stateOK A n s.second &&
  Propagation.stateOK A n s.blend &&
  Propagation.stateOK A n s.third &&
  Propagation.stateOK A n s.output &&
  stageOK dx s.dt old s.first s.budget.e1 &&
  stageOK dx s.dt s.first s.second s.budget.e2 &&
  affineOK n Scalar.threeQuarters old Scalar.quarter s.second s.blend s.budget.r2 &&
  stageOK dx s.dt s.blend s.third s.budget.e3 &&
  affineOK n Scalar.third old Scalar.twoThirds s.third s.output s.budget.r3

def stepOK (dx : Float) (x A : Rat) (n : Nat) (old : Array Float) (s : Step) : Bool :=
  stepOKWith Propagation.stepOK dx x A n old s

def sharedStepOK (dx : Float) (x A : Rat) (n : Nat) (old : Array Float) (s : Step) : Bool :=
  stepOK dx x A n old s

theorem sharedSSPRK3StepOK_eq (dx : Float) (x A : Rat) (n : Nat) (old : Array Float) (s : Step) :
    sharedStepOK dx x A n old s = stepOK dx x A n old s := rfl

def inputAt (initial : Array Float) (steps : Array Step) (k : Nat) : Array Float :=
  match k with
  | 0 => initial
  | j + 1 => steps[j]!.output

def checkTraceWith (stageOK : Float → Rat → Rat → Nat → Array Float → Step → Bool)
    (dx radius : Float) (initial : Array Float) (expectedSteps : Nat)
    (coefficients : Array UInt64) (steps : Array Step) : Option (List Rat) :=
  match value dx, value radius with
  | some x, some A =>
    let n := initial.size
    if decide (0 < x ∧ 0 ≤ A ∧ 0 < n ∧ 0 < expectedSteps ∧ steps.size = expectedSteps ∧
          coefficients = coefficientWords ∧ kernelCoefficientWords = coefficientWords) &&
        Propagation.stateOK A n initial &&
        decide (∀ k : Fin steps.size, stageOK dx x A n (inputAt initial steps k.val) steps[k] = true) then
      some (Propagation.prefixBounds x n (steps.map fun s => localBudget A s.budget))
    else none
  | _, _ => none

/-- Check the trace and return the exact rational weighted L¹ budgets for all prefixes. -/
def checkTrace (dx radius : Float) (initial : Array Float) (expectedSteps : Nat)
    (coefficients : Array UInt64) (steps : Array Step) : Option (List Rat) :=
  checkTraceWith stepOK dx radius initial expectedSteps coefficients steps

def sharedCheckTrace (dx radius : Float) (initial : Array Float) (expectedSteps : Nat)
    (coefficients : Array UInt64) (steps : Array Step) : Option (List Rat) :=
  checkTrace dx radius initial expectedSteps coefficients steps

theorem sharedCheckTrace_eq (dx radius : Float) (initial : Array Float) (expectedSteps : Nat)
    (coefficients : Array UInt64) (steps : Array Step) :
    sharedCheckTrace dx radius initial expectedSteps coefficients steps =
      checkTrace dx radius initial expectedSteps coefficients steps := rfl

end CFDLean.Exec.E1.SSPRK3
