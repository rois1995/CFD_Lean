import CFDLean.Exec.FV.Contracts.APrioriRun
import CFDLean.Exec.FV.Contracts.ShadowEvidence

namespace CFDLean.Exec.FV.Contracts.APriori

open FV1DDriver

private theorem comparedOutput (width : Float) (s : SavedStep Float)
    (budget : E1.SSPRK3.Budgets) :
    (E1.SSPRK3.observe width s.dt s.input budget).output =
      (Certification.reconstructedRecord .ssprk3 width s).output := rfl

/-- A successful driver observation returns the same final word array that the checker certifies. -/
theorem burgers_ssprk3_observation_output (width : Float) (s : SavedStep Float)
    (budget : E1.SSPRK3.Budgets) :
    (observedStep (M := Id) .ssprk3 (fun _ _ => ())
      ((burgersPhysics .firstOrder (.uniform width) s.input.size).fe s.dt)
      (burgersPhysics .firstOrder (.uniform width) s.input.size).blend s.input : Array Float) =
      (E1.SSPRK3.observe width s.dt s.input budget).output := by
  exact (Certification.reconstructed_output .ssprk3 width s).symm.trans
    (comparedOutput width s budget).symm

/-- A successful SSPRK3 callback receives the original input and the word-level output of the checker tableau. -/
theorem burgers_ssprk3_saved_callback (width h t : Float)
    (n i : Nat) (u : Array Float) (options : NumericalOptions) (plan : Plan)
    (save : SavedStep Float → IO Unit) (shape : u.size = n)
    (method : options.integrator = .ssprk3) :
    let physics := burgersPhysics .firstOrder (.uniform width) n
    (∃ msg, evolveStep physics options plan h t i u save = pure (.error msg)) ∨
      ∃ (saved : SavedStep Float) (summary : StageCfl), saved.number = i ∧ saved.input = u ∧
        saved.output = (E1.SSPRK3.observe width saved.dt saved.input default).output ∧
        evolveStep physics options plan h t i u save = (do
          save saved
          pure (.ok (saved, summary))) := by
  dsimp only
  rcases evolveStep_pure_callback (burgersPhysics .firstOrder (.uniform width) n)
    options plan h t i u save with failed | ⟨saved, diagnostics, number, input, observed, callback⟩
  · exact .inl failed
  · refine .inr ⟨saved, diagnostics, number, input, ?_, callback⟩
    rw [← burgers_ssprk3_observation_output width saved default, input, shape]
    simpa only [method] using observed

theorem capturedSSPRK3Trace (width : Float) (saved : List (SavedStep Float))
    (events : ∀ s ∈ saved, s.output = (E1.SSPRK3.observe width s.dt s.input default).output) :
    CapturedSSPRK3 width saved := by
  intro j hj
  exact events _ (List.getElem_mem hj)

end CFDLean.Exec.FV.Contracts.APriori
