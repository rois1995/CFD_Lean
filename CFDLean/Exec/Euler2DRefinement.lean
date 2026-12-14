import CFDLean.Exec.Euler2D
import CFDLean.Exec.FixedMeshRefinement
import CFDLean.Schemes.FixedMeshEuler

noncomputable section
namespace CFDLean.Exec.Mesh2D.Euler
open CFDLean

private theorem pressure_eq (γ : ℝ) (u : State ℝ) :
    pressure γ u = (FixedEuler.conservative u).pressure γ := by
  simp [pressure, FixedEuler.conservative, Conservative.pressure, squareSum, Fin.sum_univ_two, pow_two]

private theorem momentum_eq (a : Area ℝ) (u : State ℝ) :
    normalMomentum u a = dot (FixedEuler.conservative u).momentum (areaVector a) := by
  simp [normalMomentum, dot, FixedEuler.conservative, areaVector, Fin.sum_univ_two]

theorem physical_refines (γ : ℝ) (a : Area ℝ) (u : State ℝ) :
    physical γ a u = FixedEuler.physical γ u (areaVector a) := by
  rw [physical, pressure_eq, momentum_eq]
  funext k
  fin_cases k <;> rfl

theorem flux_refines (γ : ℝ) (a : Area ℝ) (l r : State ℝ) :
    flux γ abs Real.sqrt max a l r = FixedEuler.flux γ (areaVector a) l r := by
  have ha : a.1 * a.1 + a.2 * a.2 = dot (areaVector a) (areaVector a) := by
    simp [dot, areaVector, Fin.sum_univ_two]
  funext k
  change (1 / 2 : ℝ) * (physical γ a l k + physical γ a r k) -
    (waveSpeed γ abs Real.sqrt max a l r * (1 / 2)) * (r k - l k) =
    FixedEuler.flux γ (areaVector a) l r k
  unfold waveSpeed
  simp only [pressure_eq, momentum_eq, ha, physical_refines]
  rfl

theorem euler_step_refines {n ni nb : Nat} (m : Mesh ℝ n ni nb) (γ dt : ℝ)
    (u : Values (State ℝ) n) (ext : Values (State ℝ) nb) (i : Fin n) :
    (Mesh2D.step m (· • ·) (flux γ abs Real.sqrt max) dt u ext)[i] =
      FixedEuler.step γ (geometry m) dt (fun j => u[j]) (fun j => ext[j]) i := by
  apply (step_refines m _ dt u ext i).trans
  unfold FixedEuler.step
  congr 2 <;> funext j <;> simp [transfers, flux_refines, geometry, FixedEuler.inside, FixedEuler.outside]

end CFDLean.Exec.Mesh2D.Euler
