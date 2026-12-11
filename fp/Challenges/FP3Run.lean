import CFDLean.Exec.FV.Contracts.APrioriRun

/-! Independent statement of the certificate emitted for uniform first-order Burgers SSPRK3. -/
set_option warningAsError false

namespace CFDLeanFP.BurgersFE

open CFDLean CFDLean.Exec CFDLean.Exec.FV.Contracts.APriori
open E1 E1.SSPRK3

structure DecodedCells {n : Nat} (words : Array Float) (q : Fin n → ℚ) : Prop where
  size : words.size = n
  word : ∀ i, words[i.val]?.bind E1.value = some (q i)

theorem ssprk3_manifest_sound (req : Request) (n : Nat) (planned : Option Nat) (width : Float)
    (initial : Array Float) (count : Nat) (saved : List (FV1DDriver.SavedStep Float))
    (params : PreparedSSPRK3 req n width initial) (qualification : String) {row : Lean.Json}
    (prepared : prepareSSPRK3 req n planned width initial = .ok params)
    (issued : issuePreparedSSPRK3 params count saved qualification = .ok row)
    (captured : CapturedSSPRK3 width saved) :
    ∃ rows : List Lean.Json,
      prepareSSPRK3 req n planned width initial = .ok params ∧
      (let rat (q : ℚ) := Lean.toJson (toString q)
       let inputs := params.inputs
       let bounds := params.bounds
       let budgets := bounds.stageBudgets
       row = Lean.Json.mkObj [
         ("status", "accepted"), ("norm", "weighted-l1"), ("integrator", "ssprk3"),
         ("B₀", rat inputs.B₀), ("B", rat inputs.B), ("d", rat inputs.d), ("T", rat inputs.T),
         ("budget", rat req.budget), ("N", Lean.toJson n), ("K", Lean.toJson req.maxSteps),
         ("stage_allowances", Lean.Json.mkObj [("e1", rat budgets.e1), ("e2", rat budgets.e2),
           ("r2", rat budgets.r2), ("e3", rat budgets.e3), ("r3", rat budgets.r3)]),
         ("operation_peaks", Lean.Json.mkObj [("euler", rat bounds.euler.peak),
           ("middle_blend", rat bounds.middle.peak), ("final_blend", rat bounds.final.peak)]),
         ("stage_growth", rat bounds.growth), ("local_allowance", rat (bounds.localAllowance inputs.B)),
         ("native_qualification", Lean.toJson qualification), ("prefixes", Lean.toJson rows)]) ∧
      saved.length = count ∧ 0 < count ∧ count ≤ req.maxSteps ∧ rows.length = count + 1 ∧
      ∀ k ≤ count, (∀ j < k, E1.value (wordAt saved j) = some (timeAt saved j) ∧
          0 ≤ timeAt saved j ∧ timeAt saved j ≤ params.inputs.T) ∧
        rows[k]? = some (Lean.Json.mkObj [("prefix", Lean.toJson k),
          ("weighted_l1_upper_bound", Lean.toJson (toString (params.boundAt k)))]) ∧
        params.boundAt k ≤ req.budget ∧
        ∃ qs : Fin n → ℚ, DecodedCells (stateAt initial saved k) qs ∧
          (∀ i, |qs i| ≤ params.inputs.B₀ + (k : ℚ) * params.bounds.growth) ∧
          letI : NeZero n := ⟨Nat.ne_of_gt params.inputs.positiveCells⟩
          let exactState := exactTrajectory (params.inputs.d : ℝ)
            (fun j => (timeAt saved j : ℝ)) (Restart.real params.inputs.frame.vec) k
          exactState ∈ Box n (params.inputs.B₀ : ℝ) ∧
          (params.inputs.d : ℝ) * Time.l1Distance (Restart.real qs) exactState ≤ (params.boundAt k : ℝ) := sorry

end CFDLeanFP.BurgersFE
