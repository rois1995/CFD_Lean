import CFDLean.Exec.FV.Contracts.APrioriRun

/-! FP2-RUN pure checker tranche. The verified driver-capture relation
appears explicitly in the theorem. -/
set_option warningAsError false

namespace CFDLeanFP.BurgersFE

open CFDLean CFDLean.Exec CFDLean.Exec.FV.Contracts.APriori
open E1 E1.Interval

theorem manifest_sound (req : Request) (n : Nat) (planned : Option Nat) (width : Float)
    (initial : Array Float) (count : Nat) (saved : List (FV1DDriver.SavedStep Float))
    {rows : List Lean.Json} (checked : issue req n planned width initial count saved = .ok rows)
    (captured : CapturedFE width saved) (k : Nat) (within : k ≤ count) :
    ∃ params, prepare req n planned width initial = .ok params ∧
      rows[k]? = some (prefixJson params k) ∧ (boundAt params k) ≤ req.budget ∧
      ∃ qs : Fin n → ℚ,
        (∀ i, E1.value (Restart.view n (stateAt initial saved k) i) = some (qs i)) ∧
        letI : NeZero n := ⟨Nat.ne_of_gt params.positiveCells⟩
        let exactState := ((List.range k).map (timeAt saved)).foldl
          (fun state t => Restart.realStep .forwardEuler params.d t state) (Restart.real params.frame.vec)
        exactState ∈ Set.Icc (fun _ => -(params.B₀ : ℝ)) (fun _ => (params.B₀ : ℝ)) ∧
          (params.d : ℝ) * Time.l1Distance (Restart.real qs) exactState ≤ (boundAt params k : ℝ) := sorry

end CFDLeanFP.BurgersFE
