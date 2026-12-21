import CFDLean.Exec.FV.Contracts.Blocks.Tableau
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! A signed ledger uses the same stage visits and blend weights as the state. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Blocks

variable {T X S : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup S] [Module ℝ S]

structure SignedStage (X S : Type) where
  state : X
  transport : S
  debit : ℝ

def SignedStage.forward {L : Type}
    (visit : L → T → T → X → SignedStage X S)
    (label : L) (time dt : T) (input : SignedStage X S) : SignedStage X S :=
  let step := visit label time dt input.state
  ⟨step.state, input.transport + step.transport, input.debit + step.debit⟩

def SignedStage.mix (a : ℝ) (left : SignedStage X S) (b : ℝ) (right : SignedStage X S) :
    SignedStage X S :=
  ⟨a • left.state + b • right.state, a • left.transport + b • right.transport,
    a * left.debit + b * right.debit⟩

def signedTableau (tab : ShuOsherTableau ℝ) (clock : ℝ → T → T → T)
    (visit : Fin tab.count → T → T → X → SignedStage X S)
    (time dt : T) (initial : X) : SignedStage X S :=
  runTableau (M := Id) tab clock (SignedStage.forward visit) (fun _ => SignedStage.mix)
    time dt ⟨initial, 0, 0⟩

/-- Adding the ledger preserves the trajectory of the supplied FE visits. -/
theorem signedTableau_state (tab : ShuOsherTableau ℝ) (clock : ℝ → T → T → T)
    (visit : Fin tab.count → T → T → X → SignedStage X S)
    (time dt : T) (initial : X) :
    (signedTableau tab clock visit time dt initial).state =
      runTableau (M := Id) tab clock (fun label stage step u => (visit label stage step u).state)
        (fun _ a l b r => a • l + b • r) time dt initial :=
  runTableau_id_map tab clock SignedStage.state _ _ _ _ (by intros; rfl) (by intros; rfl) time dt _

/-- The signed debit of each FE visit may include outward transport, dissipation
and a fixed allowance. Its sign is unrestricted. -/
theorem ssprk_signed_balance (tab : ShuOsherTableau ℝ) (contract : TimeContract tab)
    (clock : ℝ → T → T → T) (visit : Fin tab.count → T → T → X → SignedStage X S)
    (time dt : T) {initial : X} {domain : Set X} {entropy : X → ℝ}
    (convex : ConvexOn ℝ domain entropy) (initialMem : initial ∈ domain) (amount : X →ₗ[ℝ] S)
    (safe : Fin tab.count → T → T → X → Prop)
    (guards : StageSafety tab clock (SignedStage.forward visit) (fun _ => SignedStage.mix)
      (fun label stage step x => safe label stage step x.state) time dt ⟨initial, 0, 0⟩)
    (localBalance : ∀ label stage step u, u ∈ domain → safe label stage step u →
      let next := visit label stage step u
      next.state ∈ domain ∧ amount next.state + next.transport = amount u ∧
        entropy next.state + next.debit ≤ entropy u) :
    let out := signedTableau tab clock visit time dt initial
    out.state ∈ domain ∧ amount out.state + out.transport = amount initial ∧
      entropy out.state + out.debit ≤ entropy initial := by
  let invariant (x : SignedStage X S) := x.state ∈ domain ∧
    amount x.state + x.transport = amount initial ∧ entropy x.state + x.debit ≤ entropy initial
  refine runTableau_preserves tab contract clock _ _ invariant _ time dt _ ?_ ?_ ?_ guards
  · simpa [invariant] using initialMem
  · intro label stage step x hx ready
    obtain ⟨mem, mass, budget⟩ := localBalance label stage step x.state hx.1 ready
    refine ⟨mem, ?_, ?_⟩
    · change amount (visit label stage step x.state).state +
        (x.transport + (visit label stage step x.state).transport) = amount initial
      rw [add_comm x.transport (visit label stage step x.state).transport, ← add_assoc, mass, hx.2.1]
    · change entropy (visit label stage step x.state).state +
        (x.debit + (visit label stage step x.state).debit) ≤ entropy initial
      linarith only [budget, hx.2.2]
  · intro _ a left b right ha hb normalized hl hr
    refine ⟨convex.1 hl.1 hr.1 ha hb normalized, ?_, ?_⟩
    · change amount (a • left.state + b • right.state) +
        (a • left.transport + b • right.transport) = amount initial
      simp only [map_add, LinearMap.map_smul]
      calc
        _ = a • (amount left.state + left.transport) + b • (amount right.state + right.transport) := by
          simp only [smul_add]
          abel
        _ = amount initial := by rw [hl.2.1, hr.2.1, ← add_smul, normalized, one_smul]
    · change entropy (a • left.state + b • right.state) +
        (a * left.debit + b * right.debit) ≤ entropy initial
      have jensen := convex.2 hl.1 hr.1 ha hb normalized
      simp only [smul_eq_mul] at jensen
      calc
        _ ≤ a * (entropy left.state + left.debit) +
              b * (entropy right.state + right.debit) := by linarith only [jensen]
        _ ≤ a * entropy initial + b * entropy initial :=
          add_le_add (mul_le_mul_of_nonneg_left hl.2.2 ha) (mul_le_mul_of_nonneg_left hr.2.2 hb)
        _ = entropy initial := by rw [← add_mul, normalized, one_mul]

end CFDLean.Exec.FV.Contracts.EulerHO
