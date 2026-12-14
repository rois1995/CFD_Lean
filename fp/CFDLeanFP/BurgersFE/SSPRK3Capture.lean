import CFDLean.Verification.ContractsAPrioriSSPRK3Capture

namespace CFDLeanFP.BurgersFE

open CFDLean CFDLean.Exec CFDLean.Exec.FV.Contracts.APriori FV1DDriver

theorem scheduled_step_emits_pure_output {S : Type} (physics : Physics S) (options : NumericalOptions)
    (plan : Plan) (h t : Float) (i : Nat) (u : Array S) (emit : SavedStep S → IO Unit) :
    (∃ msg, evolveStep physics options plan h t i u emit = pure (.error msg)) ∨
      ∃ (saved : SavedStep S) (summary : StageCfl), saved.number = i ∧ saved.input = u ∧
        saved.output = observedStep (M := Id) options.integrator (fun _ _ => ())
          (physics.fe saved.dt) physics.blend u ∧
        evolveStep physics options plan h t i u emit = (do
          emit saved
          pure (.ok (saved, summary))) :=
  FV1DDriver.evolveStep_pure_callback physics options plan h t i u emit

theorem uniform_burgers_ssprk3_emits_observed_output (width h t : Float)
    (n i : Nat) (u : Array Float) (options : NumericalOptions) (plan : Plan)
    (emit : SavedStep Float → IO Unit) (shape : u.size = n)
    (method : options.integrator = .ssprk3) :
    let physics := burgersPhysics .firstOrder (.uniform width) n
    (∃ msg, evolveStep physics options plan h t i u emit = pure (.error msg)) ∨
      ∃ (saved : SavedStep Float) (summary : StageCfl), saved.number = i ∧ saved.input = u ∧
        saved.output = (E1.SSPRK3.observe width saved.dt saved.input default).output ∧
        evolveStep physics options plan h t i u emit = (do
          emit saved
          pure (.ok (saved, summary))) :=
  burgers_ssprk3_saved_callback width h t n i u options plan emit shape method

theorem ssprk3_emitted_prefix_is_captured (width : Float) (trace : List (SavedStep Float))
    (emitted : ∀ s ∈ trace, s.output = (E1.SSPRK3.observe width s.dt s.input default).output) :
    CapturedSSPRK3 width trace :=
  capturedSSPRK3Trace width trace emitted

end CFDLeanFP.BurgersFE
