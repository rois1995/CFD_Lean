import CFDLean.Physics.Euler.PhysicalFlux
import CFDLean.Discrete.FixedGeometry
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace CFDLean.FixedEuler

abbrev State (α : Type) := Fin 4 → α

def conservative (u : State ℝ) : Conservative 2 := ⟨u 0, ![u 1,u 2], u 3⟩
def components (u : Conservative 2) : State ℝ := ![u.density,u.momentum 0,u.momentum 1,u.energy]

def physical (γ : ℝ) (u : State ℝ) (a : Vector 2) : State ℝ :=
  components (physicalFlux γ (conservative u) a)

def endpoint (γ : ℝ) (u : State ℝ) (a : Vector 2) : ℝ :=
  let U := conservative u
  |dot U.momentum a / U.density| + Real.sqrt (γ * U.pressure γ / U.density) * Real.sqrt (dot a a)

def flux (γ : ℝ) (a : Vector 2) (l r : State ℝ) : State ℝ :=
  (1/2 : ℝ) • (physical γ l a + physical γ r a) -
    (max (endpoint γ l a) (endpoint γ r a) * (1/2)) • (r - l)

theorem flux_consistent (γ : ℝ) (a : Vector 2) (u : State ℝ) :
    flux γ a u u = physical γ u a := by
  ext k
  simp [flux, Pi.add_apply, Pi.smul_apply]
  ring

private def physicalMap (γ : ℝ) (u : State ℝ) : Vector 2 →ₗ[ℝ] State ℝ where
  toFun := physical γ u
  map_add' a b := by
    unfold physical
    rw [show a + b = fun i => a i + b i from rfl, physicalFlux_add]
    funext k
    fin_cases k <;> rfl
  map_smul' s a := by
    unfold physical
    rw [show s • a = fun i => s * a i from rfl, physicalFlux_mul]
    funext k
    fin_cases k <;> rfl

private theorem endpoint_neg (γ : ℝ) (u : State ℝ) (a : Vector 2) :
    endpoint γ u (-a) = endpoint γ u a := by
  have hn : dot (conservative u).momentum (-a) = -dot (conservative u).momentum a := by
    simp only [dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hl : dot (-a) (-a) = dot a a := by simp only [dot, Pi.neg_apply, neg_mul_neg]
  simp [endpoint, hn, hl, neg_div]

theorem flux_reverse (γ : ℝ) (a : Vector 2) (l r : State ℝ) :
    flux γ (-a) r l = -flux γ a l r := by
  have h (u : State ℝ) : physical γ u (-a) = -physical γ u a := (physicalMap γ u).map_neg a
  rw [flux, flux, h, h, endpoint_neg, endpoint_neg, max_comm (endpoint γ r a)]
  ext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply]
  ring

variable {C I B : Type*} [DecidableEq C] [Fintype I] [Fintype B]
variable (γ : ℝ) (g : FixedMesh.Geometry 2 C I B)

def inside (u : C → State ℝ) (j : I) :=
  flux γ (g.interiorArea j) (u (g.interfaces.tail j)) (u (g.interfaces.head j))

def outside (u : C → State ℝ) (ext : B → State ℝ) (j : B) :=
  flux γ (g.boundaryArea j) (u (g.interfaces.owner j)) (ext j)

def step (dt : ℝ) (u : C → State ℝ) (ext : B → State ℝ) :=
  FixedMesh.step g.volume dt u (FixedMesh.residual g.interfaces (inside γ g u) (outside γ g u ext))

theorem constant_step (dt : ℝ) (k : State ℝ) (ext : B → State ℝ) (i : C)
    (compatible : ∀ b, outside γ g (fun _ => k) ext b = physical γ k (g.boundaryArea b))
    (closed : FixedMesh.residual g.interfaces g.interiorArea g.boundaryArea i = 0) :
    step γ g dt (fun _ => k) ext i = k := by
  apply FixedMesh.step_zero_residual
  apply FixedMesh.constant_residual g.interfaces (physicalMap γ k) _ _ _ _ _ compatible i closed
  intro f
  exact flux_consistent γ _ k

theorem component_balance [Fintype C] (positive : ∀ i, 0 < g.volume i) (dt : ℝ)
    (u : C → State ℝ) (ext : B → State ℝ) (k : Fin 4) :
    ∑ i, g.volume i * step γ g dt u ext i k =
      (∑ i, g.volume i * u i k) - dt * ∑ b, outside γ g u ext b k := by
  simpa [step, Finset.sum_apply] using congrFun
    (FixedMesh.step_balance g.interfaces g.volume positive dt u (inside γ g u) (outside γ g u ext)) k

end CFDLean.FixedEuler
