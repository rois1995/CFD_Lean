import CFDLean.Exec.Euler2DRefinement
import Mathlib.Tactic.NormNum.RealSqrt

noncomputable section
namespace ReviewCases.FixedEuler
open CFDLean CFDLean.FixedEuler

private def left : State ℝ := ![2,2,-2,7]
private def right : State ℝ := ![4,4,-4,14]
private def normal : Vector 2 := ![-1,2]
private def expected : State ℝ := ![-17,-49/2,32,-82]

theorem admissible : (conservative left).Admissible 2 ∧ (conservative right).Admissible 2 := by
  norm_num [Conservative.Admissible, Conservative.pressure, squareSum, Fin.sum_univ_two, conservative, left, right]

private theorem speeds : endpoint 2 left normal = 8 ∧ endpoint 2 right normal = 8 := by
  norm_num [endpoint, conservative, Conservative.pressure, squareSum, dot, Fin.sum_univ_two, left, right, normal,
    Real.mul_self_sqrt]

theorem shared : flux 2 normal left right = expected := by
  rw [flux, speeds.1, speeds.2]
  funext k
  fin_cases k <;> norm_num [physical, components, physicalFlux, conservative, Conservative.pressure,
    squareSum, dot, Fin.sum_univ_two, normal, left, right, expected]

theorem reversed : flux 2 (-normal) right left = -expected := by rw [flux_reverse, shared]

private def mesh : FixedMesh.Geometry 2 Bool Unit (Fin 4) where
  interfaces := ⟨fun _ => false, fun _ => true, fun _ => by decide, ![false,false,true,true]⟩
  volume i := if i then 2 else 1
  interiorArea _ := normal
  boundaryArea := ![![0,-2],![1,0],![1,2],![-2,0]]

private def means (i : Bool) := if i then right else left
private def ext (b : Fin 4) := means (mesh.interfaces.owner b)

private theorem exterior (b : Fin 4) :
    outside 2 mesh means ext b =
      (![![4,4,-14,24],![2,7,-2,12],![-4,6,24,-24],![-8,-28,8,-48]] : Fin 4 → State ℝ) b := by
  unfold outside ext
  rw [flux_consistent]
  funext k
  fin_cases b <;> fin_cases k <;> norm_num [physical, components, physicalFlux, conservative, Conservative.pressure,
    squareSum, dot, Fin.sum_univ_two, mesh, means, left, right]

theorem updated (i : Bool) : step 2 mesh (1/8) means ext i =
    if i then ![59/16,123/32,-4,107/8] else ![27/8,59/16,-4,51/4] := by
  have h (j : Unit) : inside 2 mesh means j = expected := shared
  unfold step FixedMesh.step FixedMesh.residual
  simp only [h, exterior, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_four]
  funext k
  cases i <;> fin_cases k <;> norm_num [FixedMesh.interior, mesh, means, left, right, expected]

end ReviewCases.FixedEuler
