import CFDLean.Exec.FV.Contracts.APrioriRun

namespace CFDLean.Exec.FV.Contracts.APriori

open FV1DDriver

def CapturedStep (width : Float) (s : SavedStep Float) : Prop :=
  let p := burgersPhysics .firstOrder (.uniform width) s.input.size
  s.output = (observedStep (M := Id) .forwardEuler (fun _ _ => ()) (p.fe s.dt) p.blend s.input : Array Float)

theorem burgers_fe_saved_callback (width h t : Float)
    (n i : Nat) (u : Array Float) (options : NumericalOptions) (plan : Plan)
    (save : SavedStep Float → IO Unit) (shape : u.size = n)
    (method : options.integrator = .forwardEuler) :
    let physics := burgersPhysics .firstOrder (.uniform width) n
    (∃ msg, evolveStep physics options plan h t i u save = pure (.error msg)) ∨
      ∃ (saved : SavedStep Float) (summary : StageCfl), saved.number = i ∧ saved.input = u ∧
        CapturedStep width saved ∧
        evolveStep physics options plan h t i u save = (do
          save saved
          pure (.ok (saved, summary))) := by
  dsimp only
  rcases evolveStep_fe_callback (burgersPhysics .firstOrder (.uniform width) n) options
    plan h t i u save method with failed | ⟨step, diagnostics, number, input, observed, callback⟩
  · exact .inl failed
  · refine .inr ⟨step, diagnostics, number, input, ?_, callback⟩
    simpa [CapturedStep, input, shape] using observed

theorem capturedTrace (width : Float) (saved : List (SavedStep Float))
    (events : ∀ s ∈ saved, CapturedStep width s) : CapturedFE width saved := by
  intro j hj
  exact events _ (List.getElem_mem hj)

theorem burgers_projection_preserves_words (a : Array Float) :
    a.flatMap (fun x => ([x] : List Float).toArray) = a := by
  simp

end CFDLean.Exec.FV.Contracts.APriori
