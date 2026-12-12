import CFDLean.Exec.FV1DRefinement
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.RealSqrt

noncomputable section
namespace CFDLean.Exec.FV1D

private def wave (ρ : ℝ) := triple ρ ρ (2+ρ/2)
private def model := euler (1 : ℝ) 2 2 abs Real.sqrt max

private abbrev controlStep (half dx dt : ℝ) (old : Array (EulerState ℝ)) :=
  FV.Periodic1D.advanceFirstOrderArray model.sub model.scale
    (fun L R => FV.rusanov (model.toShared L (fun _ => true)) half () L R) dt old (fun _ => dx)

private theorem entry (half dx dt : ℝ) (old : Array (EulerState ℝ))
    (j : Nat) (hj : j < old.size) :
    (controlStep half dx dt old)[j]'(by simpa using hj) =
      model.sub old[j]
        (model.scale (dt/dx) (model.sub
          (FV.rusanov (model.toShared old[j] (fun _ => true)) half () old[j] old[nextIdx ⟨j, hj⟩])
          (let left := old[prevIdx ⟨j, hj⟩]
           FV.rusanov (model.toShared left (fun _ => true)) half () left old[j]))) := by
  have output := congrArg (fun values : Array (EulerState ℝ) => values[j]!)
    (FV.Periodic1D.advanceFirstOrderArray_eq model.sub model.scale
      (fun L R => FV.rusanov (model.toShared L (fun _ => true)) half () L R) dt old (fun _ => dx))
  simpa only [getElem!_pos, FV.Periodic1D.size_advanceFirstOrderArray, Array.size_ofFn, Array.getElem_ofFn, Fin.getElem_fin, hj]
    using output

/-- Nine entries of the actual array output, including the wraparound face. -/
example : controlStep (1/2) 1 (1/16) #[wave 1, wave 4, wave 9] =
    #[triple (35/16) (35/16) (99/32), triple (121/32) (121/32) (249/64),
      triple (257/32) (257/32) (385/64)] := by
  apply Array.ext (by simp)
  intro j hj _
  have h : j < 3 := by simpa using hj
  rw [entry _ _ _ _ j (by simpa using hj)]
  funext k
  interval_cases j <;> fin_cases k <;> norm_num [Model.rusanov_toShared_eq_components, nextIdx, prevIdx, model, euler, pressure, wave]

example : FV.Periodic1D.advanceFirstOrderArray (burgers (α := ℝ)).sub burgers.scale
    (fun L R => FV.rusanov (burgers.toShared L (fun _ => true)) (1/2) () L R)
    (1/8) #[1, -2, 4] (fun _ => 1) =
    Compatibility.uniformBurgersFirstOrder 1 (1/8) #[1, -2, 4] :=
  burgers_stepArray_eq_shared 1 (1/8) #[1, -2, 4]

example : controlStep (1/2) 1 1 #[] = #[] := Array.eq_empty_of_size_eq_zero (by simp)

example : controlStep (1/2) 1 1 #[triple 1 2 3] = #[triple 1 2 3] := by
  apply Array.ext (by simp)
  intro j hj _
  have h : j < 1 := by simpa using hj
  have hj' : j = 0 := by omega
  subst j
  rw [entry _ _ _ _ 0 (by simp)]
  funext k
  fin_cases k <;> norm_num [Model.rusanov_toShared_eq_components, nextIdx, prevIdx, model, euler, pressure]

example : controlStep (1/2) 1 0 #[wave 1, wave 4, wave 9] = #[wave 1, wave 4, wave 9] := by
  apply Array.ext (by simp)
  intro j hj _
  rw [entry _ _ _ _ j (by simpa using hj)]
  funext k
  simp [model, euler]

end CFDLean.Exec.FV1D
