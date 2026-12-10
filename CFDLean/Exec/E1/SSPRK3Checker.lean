import CFDLean.Exec.E1.PropagationChecker

namespace CFDLean.Exec.E1.SSPRK3

open CFDLean.Exec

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
  let first := eulerStepArray dx dt old
  let second := eulerStepArray dx dt first
  let blend := axpby Scalar.threeQuarters old Scalar.quarter second
  let third := eulerStepArray dx dt blend
  ⟨dt, first, second, blend, third, axpby Scalar.third old Scalar.twoThirds third, budget⟩

theorem observe_output (dx dt : Float) (old : Array Float) (b : Budgets) :
    (observe dx dt old b).output = ssprk3StepArray dx dt old := rfl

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
  stepOKWith Propagation.sharedStepOK dx x A n old s

theorem sharedSSPRK3StepOK_eq (dx : Float) (x A : Rat) (n : Nat) (old : Array Float) (s : Step) :
    sharedStepOK dx x A n old s = stepOK dx x A n old s := by
  simp only [sharedStepOK, stepOK, stepOKWith, Propagation.sharedPropagationStepOK_eq]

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
  checkTraceWith sharedStepOK dx radius initial expectedSteps coefficients steps

theorem sharedCheckTrace_eq (dx radius : Float) (initial : Array Float) (expectedSteps : Nat)
    (coefficients : Array UInt64) (steps : Array Step) :
    sharedCheckTrace dx radius initial expectedSteps coefficients steps =
      checkTrace dx radius initial expectedSteps coefficients steps := by
  have same : sharedStepOK = stepOK := funext fun dx => funext fun x => funext fun A =>
    funext fun n => funext fun old => funext fun step => sharedSSPRK3StepOK_eq dx x A n old step
  simp only [sharedCheckTrace, checkTrace, same]

end CFDLean.Exec.E1.SSPRK3
