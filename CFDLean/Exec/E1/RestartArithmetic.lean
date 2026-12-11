import CFDLean.Exec.E1.SharedInterval
import CFDLean.Exec.E1.RestartTrajectory
import CFDLean.Exec.E1.ExactStep
import CFDLean.Exec.E1.IntervalTrajectory

namespace CFDLean.Exec.E1.Restart

open CFDLean.Burgers.Rusanov CFDLean.Time FV1D.Compatibility
open scoped CFDLean.Exec.E1 BigOperators
open CFDLean.Exec.E1.Interval (Method)

def view {α : Type} [Inhabited α] (n : ℕ) (u : Array α) : Fin n → α :=
  fun i => u[i.val]!

@[simp] theorem view_ofFn {α : Type} [Inhabited α] {n : ℕ} (u : Fin n → α) :
    view n (Array.ofFn u) = u := by
  funext i
  simp [view, getElem!_pos, i.isLt]

def real {n : ℕ} (u : Fin n → ℚ) : Fin n → ℝ := fun i => u i

def ratDistance {n : ℕ} (u v : Fin n → ℚ) : ℚ :=
  (List.ofFn fun i => |u i - v i|).sum

theorem cast_distance {n : ℕ} (u v : Fin n → ℚ) :
    (ratDistance u v : ℝ) = l1Distance (real u) (real v) := by
  simp [ratDistance, real, l1Distance, List.sum_ofFn]

def ratMix {n : ℕ} (a : ℚ) (u : Fin n → ℚ) (b : ℚ) (v : Fin n → ℚ) : Fin n → ℚ :=
  fun i => a*u i + b*v i

theorem cast_mix {n : ℕ} (a : ℚ) (u : Fin n → ℚ) (b : ℚ) (v : Fin n → ℚ) :
    real (ratMix a u b v) = mix (a : ℝ) (real u) (b : ℝ) (real v) := by
  funext i
  simp [real, ratMix, mix]

-- Materialize each stage once so a cell lookup does not recompute the whole stencil.
def ratEuler {n : ℕ} (dx dt : ℚ) (u : Fin n → ℚ) : Array ℚ :=
  uniformBurgersFirstOrder dx dt (Array.ofFn u)

def sharedRatEuler {n : ℕ} (dx dt : ℚ) (u : Fin n → ℚ) : Array ℚ :=
  Method.sharedStep .forwardEuler dx dt (Array.ofFn u)

/-- The rational restart also materializes the indexed transfer once per face. -/
@[csimp] theorem ratEuler_compiled : @ratEuler = @sharedRatEuler := rfl

theorem cast_euler {n : ℕ} [NeZero n] (dx dt : ℚ) (u : Fin n → ℚ) :
    real (view n (ratEuler dx dt u)) = eulerStep (finGrid n) (dx : ℝ) (dt : ℝ) (real u) := by
  have rep := uniformBurgersFirstOrder_refines (dx : ℝ) (dt : ℝ) (represents_ofFn (real u))
  have arr := ((represents_iff_eq_ofFn _ _).mp rep)
  have fcast : (Array.ofFn u).map (fun q : ℚ => (q : ℝ)) = Array.ofFn (real u) := by
    simp only [Array.map_ofFn]
    rfl
  rw [← fcast, ← cast_shared_step] at arr
  funext i
  have hi : i.val < (uniformBurgersFirstOrder dx dt (Array.ofFn u)).size := by
    simp [uniformBurgersFirstOrder]
  have h := congrArg (fun a : Array ℝ => a[i.val]!) arr
  simpa [real, ratEuler, view, getElem!_pos, hi] using h

/-- Use the same exact tableau as the dyadic path, with the restart centres as input. -/
def ratStep {n : ℕ} (method : Method) (dx dt : ℚ) (u : Fin n → ℚ) : Array ℚ :=
  method.sharedStep dx dt (Array.ofFn u)

noncomputable def realStep {n : ℕ} [NeZero n] (method : Method) (dx dt : ℚ) :
    (Fin n → ℝ) → Fin n → ℝ :=
  match method with
  | .forwardEuler => eulerStep (finGrid n) (dx : ℝ) (dt : ℝ)
  | .ssprk3 => ssprk3Step (finGrid n) (dx : ℝ) (dt : ℝ)

/-- The interval adapter and shadow comparison follow the same real step. -/
theorem sharedExact_eq {n : Nat} [NeZero n] (method : Method) (dx dt : ℚ)
    (state : Fin n → ℝ) :
    Interval.sharedBurgersExact method dx dt (Array.ofFn state) =
      Array.ofFn (realStep method dx dt state) := by
  cases method
  · exact (represents_iff_eq_ofFn _ _).mp (uniformBurgersFirstOrder_refines _ _ (represents_ofFn _))
  · exact (represents_iff_eq_ofFn _ _).mp (uniformBurgersSSPRK3_refines _ _ (represents_ofFn _))

private theorem ofFn_view {n : ℕ} (a : Array ℚ) (h : a.size = n) :
    Array.ofFn (view n a) = a := by
  apply Array.ext
  · simpa using h.symm
  intro i hi hj
  simp [view, getElem!_pos, hj]

private theorem ratBlend_eq {n : ℕ} (a b : ℚ) (u : Fin n → ℚ) (v : Array ℚ)
    (h : v.size = n) :
    axpby a (Array.ofFn u) b v = Array.ofFn (ratMix a u b (view n v)) := by
  apply Array.ext
  · simp [axpby, h]
  intro i hi hj
  have hv : i < v.size := by simpa [h] using hj
  simp [axpby, ratMix, view, getElem!_pos, hv]

/-- The shared schedule preserves the former explicit stage formula, including the view at each stage. -/
theorem ratStep_eq_stages {n : ℕ} (method : Method) (dx dt : ℚ) (u : Fin n → ℚ) :
    ratStep method dx dt u =
      let H := ratEuler dx dt
      let y₁ := H u
      match method with
      | .forwardEuler => y₁
      | .ssprk3 =>
        let y₂ := H (view n y₁)
        let z := ratMix (3/4) u (1/4) (view n y₂)
        let y₃ := H z
        Array.ofFn (ratMix (1/3) u (2/3) (view n y₃)) := by
  cases method
  · rfl
  · let step := uniformBurgersFirstOrder dx dt
    let a := Array.ofFn u
    have size (w : Array ℚ) : (step w).size = w.size := by simp [step, uniformBurgersFirstOrder]
    change axpby Scalar.third a Scalar.twoThirds
      (step (axpby Scalar.threeQuarters a Scalar.quarter (step (step a)))) =
        Array.ofFn (ratMix (1/3) u (2/3)
          (view n (step (Array.ofFn (ratMix (3/4) u (1/4)
            (view n (step (Array.ofFn (view n (step a))))))))))
    have h₁ : (step a).size = n := by simp [size, a]
    rw [ofFn_view _ h₁]
    have h₂ : (step (step a)).size = n := (size _).trans h₁
    rw [ratBlend_eq _ _ u _ h₂, ratBlend_eq _ _ u _ (by simp [size])]
    rfl


theorem cast_ratStep {n : ℕ} [NeZero n] (method : Method) (dx dt : ℚ) (u : Fin n → ℚ) :
    real (view n (ratStep method dx dt u)) = realStep method dx dt (real u) := by
  cases method
  · exact cast_euler _ _ _
  · simp only [ratStep_eq_stages, view_ofFn, cast_mix, cast_euler, Rat.cast_div, Rat.cast_ofNat, realStep]
    rfl

theorem halfCFL_mem {n : ℕ} [NeZero n] (method : Method) {dx dt A : ℚ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hA : 0 ≤ A) (cap : 2*A*dt ≤ dx)
    {u : Fin n → ℝ} (hu : u ∈ Set.Icc (fun _ => -(A : ℝ)) (fun _ => (A : ℝ))) :
    realStep method dx dt u ∈ Set.Icc (fun _ => -(A : ℝ)) (fun _ => (A : ℝ)) := by
  have mem (v : Fin n → ℝ) (hv : v ∈ Set.Icc (fun _ => -(A : ℝ)) (fun _ => (A : ℝ))) :
      eulerStep (finGrid n) (dx : ℝ) (dt : ℝ) v ∈ Set.Icc (fun _ => -(A : ℝ)) (fun _ => (A : ℝ)) :=
    halfCFL_euler_mem (finGrid n) (by exact_mod_cast hdx) (by exact_mod_cast hdt)
      (by exact_mod_cast hA) (by exact_mod_cast cap) hv
  cases method
  · exact mem _ hu
  · exact SSP.ssprk3_mem _ _ (convex_Icc _ _) mem u hu

theorem eulerStepArray_rat_eqGeneric (dx dt : ℚ) (u : Array ℚ) :
    eulerStepArray dx dt u = FV1D.Compatibility.uniformBurgersFirstOrder dx dt u :=
  FV1D.Compatibility.eulerStepArray_eqGeneric dx dt u

theorem sharedRatEuler_eq {n : ℕ} (dx dt : ℚ) (u : Fin n → ℚ) :
    sharedRatEuler dx dt u = ratEuler dx dt u :=
  rfl


def sharedRatStep {n : ℕ} (method : Method) (dx dt : ℚ) (u : Fin n → ℚ) : Array ℚ :=
  ratStep method dx dt u

theorem sharedRatStep_eq {n : ℕ} (method : Method) (dx dt : ℚ) (u : Fin n → ℚ) :
    sharedRatStep method dx dt u = ratStep method dx dt u := rfl

end CFDLean.Exec.E1.Restart
