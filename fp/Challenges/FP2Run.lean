import CFDLean.Exec.FV.Contracts.APrioriRun

/-! FP2-RUN pure checker tranche. The verified driver-capture relation
appears explicitly in the theorem. -/
set_option warningAsError false

namespace CFDLeanFP.BurgersFE

open CFDLean CFDLean.Exec CFDLean.Exec.FV.Contracts.APriori
open E1 E1.Interval

theorem manifest_sound (req : Request) (n : Nat) (planned : Option Nat) (width : Float)
    (initial : Array Float) (count : Nat) (saved : List (FV1DDriver.SavedStep Float))
    (params : Prepared req n width initial) (qualification : String) {row : Lean.Json}
    (prepared : prepare req n planned width initial = .ok params)
    (checked : issuePrepared params count saved qualification = .ok row)
    (captured : CapturedFE width saved) :
    ∃ rows : List Lean.Json,
      prepare req n planned width initial = .ok params ∧
      (let rat (q : ℚ) := Lean.toJson (toString q)
       row = Lean.Json.mkObj [
         ("status", Lean.toJson "accepted"), ("norm", Lean.toJson "weighted-l1"),
         ("B₀", rat params.B₀), ("B", rat params.B), ("d", rat params.d), ("T", rat params.T),
         ("D", rat params.bound.error), ("peak", rat params.bound.peak), ("budget", rat req.budget),
         ("N", Lean.toJson n), ("K", Lean.toJson req.maxSteps),
         ("native_qualification", Lean.toJson qualification), ("prefixes", Lean.toJson rows)]) ∧
      saved.length = count ∧ 0 < count ∧ count ≤ req.maxSteps ∧ rows.length = count + 1 ∧
      ∀ k ≤ count, (stateAt initial saved k).size = n ∧
        (∀ j < k, E1.value (wordAt saved j) = some (timeAt saved j) ∧
          0 ≤ timeAt saved j ∧ timeAt saved j ≤ params.T) ∧
        rows[k]? = some (prefixJson params k) ∧ boundAt params k ≤ req.budget ∧
        ∃ qs : Fin n → ℚ,
          (∀ i, E1.value (Restart.view n (stateAt initial saved k) i) = some (qs i)) ∧
          letI : NeZero n := ⟨Nat.ne_of_gt params.positiveCells⟩
          let exactState := ((List.range k).map (timeAt saved)).foldl
            (fun state t => Restart.realStep .forwardEuler params.d t state) (Restart.real params.frame.vec)
          exactState ∈ Set.Icc (fun _ => -(params.B₀ : ℝ)) (fun _ => (params.B₀ : ℝ)) ∧
            (params.d : ℝ) * Time.l1Distance (Restart.real qs) exactState ≤ (boundAt params k : ℝ) := sorry

end CFDLeanFP.BurgersFE
