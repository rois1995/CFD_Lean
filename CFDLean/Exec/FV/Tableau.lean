import CFDLean.Exec.Kernel

/-! One interpreter for ordered Shu–Osher FE and blend instructions. -/

namespace CFDLean.Exec.FV

inductive StageOp (α : Type) (prior : Nat) where
  | fe (abscissa : α) (input : Fin prior)
  | blend (a : α) (left : Fin prior) (b : α) (right : Fin prior)

structure ShuOsherTableau (α : Type) where
  count : Nat
  instruction : (k : Fin count) → StageOp α (k.val + 1)
  output : Fin (count + 1)

abbrev FEAction (M : Type → Type) (Stage T X : Type) :=
  Stage → (time dt : T) → X → M X

abbrev BlendAction (M : Type → Type) (Stage α X : Type) :=
  Stage → α → X → α → X → M X

/-- Slot zero is the initial state. Each later slot is computed once, in instruction order. -/
def runTableau {M : Type → Type} [Monad M] {α T X : Type}
    (tab : ShuOsherTableau α) (stageTime : α → T → T → T)
    (feAction : FEAction M (Fin tab.count) T X)
    (blendAction : BlendAction M (Fin tab.count) α X) (time dt : T) (initial : X) : M X := do
  let values ← evaluate tab.count (Nat.le_refl _)
  return values[tab.output]
where
  evaluate (count : Nat) (bound : count ≤ tab.count) : M (Vector X (count + 1)) :=
    match count with
    | 0 => pure #v[initial]
    | k + 1 => do
      let previous ← evaluate k (Nat.le_trans (Nat.le_succ k) bound)
      let label : Fin tab.count := ⟨k, bound⟩
      let value ← match tab.instruction label with
        | .fe offset input => feAction label (stageTime offset time dt) dt previous[input]
        | .blend a left b right => blendAction label a previous[left] b previous[right]
      return previous.push value

open Scalar

def feTableau {α : Type} [Zero α] : ShuOsherTableau α where
  count := 1
  instruction k := Fin.cases (.fe 0 0) (fun i => Fin.elim0 i) k
  output := 1

def ssprk2Tableau {α : Type} [Scalar α] (one : α) : ShuOsherTableau α where
  count := 3
  instruction k :=
    Fin.cases (.fe 0 0)
      (Fin.cases (.fe one 1) (Fin.cases (.blend half 0 half 2) (fun i => Fin.elim0 i))) k
  output := 3

def ssprk3Tableau {α : Type} [Scalar α] (one : α) : ShuOsherTableau α where
  count := 5
  instruction k :=
    Fin.cases (.fe 0 0)
      (Fin.cases (.fe one 1)
        (Fin.cases (.blend threeQuarters 0 quarter 2)
          (Fin.cases (.fe half 3) (Fin.cases (.blend third 0 twoThirds 4) (fun i => Fin.elim0 i))))) k
  output := 5

end CFDLean.Exec.FV
