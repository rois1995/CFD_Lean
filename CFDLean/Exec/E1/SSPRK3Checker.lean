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

def stepOK (dx : Float) (x A : Rat) (n : Nat) (old : Array Float) (s : Step) : Bool :=
  (value s.dt).any (fun t => decide (0 ≤ t ∧ 4 * A * t ≤ x)) &&
  Propagation.stateOK A n s.first &&
  Propagation.stateOK A n s.second &&
  Propagation.stateOK A n s.blend &&
  Propagation.stateOK A n s.third &&
  Propagation.stateOK A n s.output &&
  Propagation.stepOK dx s.dt old s.first s.budget.e1 &&
  Propagation.stepOK dx s.dt s.first s.second s.budget.e2 &&
  affineOK n Scalar.threeQuarters old Scalar.quarter s.second s.blend s.budget.r2 &&
  Propagation.stepOK dx s.dt s.blend s.third s.budget.e3 &&
  affineOK n Scalar.third old Scalar.twoThirds s.third s.output s.budget.r3

def inputAt (initial : Array Float) (trace : Array Step) (k : Nat) : Array Float :=
  match k with
  | 0 => initial
  | j + 1 => trace[j]!.output

/-- Check every stage and return the exact rational weighted L¹ budgets for all prefixes. -/
def checkTrace (dx radius : Float) (initial : Array Float) (expectedSteps : Nat)
    (coefficients : Array UInt64) (trace : Array Step) : Option (List Rat) :=
  match value dx, value radius with
  | some x, some A =>
    let n := initial.size
    if decide (0 < x ∧ 0 ≤ A ∧ 0 < n ∧ 0 < expectedSteps ∧ trace.size = expectedSteps ∧
          coefficients = coefficientWords ∧ kernelCoefficientWords = coefficientWords) &&
        Propagation.stateOK A n initial &&
        decide (∀ k : Fin trace.size, stepOK dx x A n (inputAt initial trace k.val) trace[k] = true) then
      some (Propagation.prefixBounds x n (trace.map fun s => localBudget A s.budget))
    else none
  | _, _ => none

end CFDLean.Exec.E1.SSPRK3
