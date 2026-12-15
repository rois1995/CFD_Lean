import CFDLean.Exec.FV.CartesianEuler
import CFDLean.Exec.FV.Contracts.Multidimensional.Thermodynamics

/-! Outward arithmetic of the packed Euler state, pressure, flux and normal rate. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.E1.Interval
open Mesh2D (Area)
open CartesianEuler (State pack)

variable {p : Nat}

abbrev EulerCartesianFits (x : State (Eval p)) (y : State ℝ) : Prop :=
  ∀ k : Fin 4, (x.get k).Fits (y.get k)

theorem eulerCartesianComponents_related (p : Nat) :
    ComponentsRelated Eval.Fits (EulerCartesianFits (p := p))
      (CartesianEuler.components (Eval p)) (CartesianEuler.components ℝ) :=
  ⟨rfl, fun h k => h k, fun x y h k => by
    change ((Vector.ofFn x).get k).Fits ((Vector.ofFn y).get k)
    rw [ofFn_get, ofFn_get]
    exact h k⟩

private theorem pack_state_related {x : Mesh2D.Euler.State (Eval p)} {y : Mesh2D.Euler.State ℝ}
    (h : ∀ i, (x i).Fits (y i)) : EulerCartesianFits (pack x) (pack y) := by
  intro i
  rw [CartesianEuler.unpack_pack x, CartesianEuler.unpack_pack y]
  exact h i

theorem eulerCartesianPressure_fits {gamma : Eval p} {g : ℝ} {x : State (Eval p)} {y : State ℝ}
    (hg : gamma.Fits g) (states : EulerCartesianFits x y) :
    (Mesh2D.Euler.pressure gamma x.get).Fits (Mesh2D.Euler.pressure g y.get) :=
  Eval.fitsMul (Eval.fitsSub hg (evalNat_fits 1))
    (Eval.fitsSub (states 3) (Eval.fitsDiv
      (Eval.fitsAdd (Eval.fitsMul (states 1) (states 1)) (Eval.fitsMul (states 2) (states 2)))
      (Eval.fitsMul (evalNat_fits 2) (states 0))))

def intervalEulerCartesianDecision (gamma : Eval p) (x : State (Eval p)) : Except Refusal Bool :=
  thermodynamicBranch (x.get 0) (fun _ => Mesh2D.Euler.pressure gamma x.get)

def intervalEulerCartesianValid (gamma : Eval p) (x : State (Eval p)) : Bool :=
  (intervalEulerCartesianDecision gamma x).toOption.getD false

noncomputable def realEulerCartesianValid (g : ℝ) (x : State ℝ) : Bool :=
  decide (0 < x.get 0) && decide (0 < Mesh2D.Euler.pressure g x.get)

theorem intervalEulerCartesianDecision_sound {gamma : Eval p} {g : ℝ} {x : State (Eval p)} {y : State ℝ}
    (hg : gamma.Fits g) (states : EulerCartesianFits x y) {b : Bool}
    (success : intervalEulerCartesianDecision gamma x = .ok b) :
    b = realEulerCartesianValid g y :=
  thermodynamicBranch_sound (states 0) (eulerCartesianPressure_fits hg states) success

def auditEulerCartesianMargins (gamma : Eval p) (x : State (Eval p)) : Except Refusal Unit :=
  checkThermodynamicMargins (x.get 0) (fun _ => Mesh2D.Euler.pressure gamma x.get)

abbrev HasEulerCartesianMargins (g : ℝ) (x : State ℝ) : Prop :=
  (eulerMargin : ℝ) ≤ x.get 0 ∧ (eulerMargin : ℝ) ≤ Mesh2D.Euler.pressure g x.get

theorem auditEulerCartesianMargins_sound {gamma : Eval p} {g : ℝ} {x : State (Eval p)} {y : State ℝ}
    (hg : gamma.Fits g) (states : EulerCartesianFits x y)
    (success : auditEulerCartesianMargins gamma x = .ok ()) : HasEulerCartesianMargins g y :=
  checkThermodynamicMargins_sound (states 0) (eulerCartesianPressure_fits hg states) success

def intervalEulerCartesianModel (gamma : Eval p) : Model (Eval p) (Area (Eval p)) (State (Eval p)) :=
  CartesianEuler.model gamma Scalar.abs evalSqrt Scalar.max (intervalEulerCartesianValid gamma)

noncomputable def realEulerCartesianModel (g : ℝ) : Model ℝ (Area ℝ) (State ℝ) :=
  CartesianEuler.model g Scalar.abs Real.sqrt Scalar.max (realEulerCartesianValid g)

theorem eulerCartesianZero_fits (gamma : Eval p) (g : ℝ) :
    EulerCartesianFits (intervalEulerCartesianModel gamma).zero (realEulerCartesianModel g).zero :=
  pack_state_related (fun _ => evalNat_fits 0)

theorem eulerCartesianAdd_fits (gamma : Eval p) (g : ℝ)
    {x y : State (Eval p)} {u v : State ℝ} (hx : EulerCartesianFits x u) (hy : EulerCartesianFits y v) :
    EulerCartesianFits ((intervalEulerCartesianModel gamma).add x y) ((realEulerCartesianModel g).add u v) :=
  pack_state_related fun k => Eval.fitsAdd (hx k) (hy k)

theorem eulerCartesianSub_fits (gamma : Eval p) (g : ℝ)
    {x y : State (Eval p)} {u v : State ℝ} (hx : EulerCartesianFits x u) (hy : EulerCartesianFits y v) :
    EulerCartesianFits ((intervalEulerCartesianModel gamma).sub x y) ((realEulerCartesianModel g).sub u v) :=
  pack_state_related fun k => Eval.fitsSub (hx k) (hy k)

theorem eulerCartesianScale_fits (gamma : Eval p) (g : ℝ)
    {a : Eval p} {b : ℝ} {x : State (Eval p)} {u : State ℝ} (ha : a.Fits b) (hx : EulerCartesianFits x u) :
    EulerCartesianFits ((intervalEulerCartesianModel gamma).scale a x) ((realEulerCartesianModel g).scale b u) :=
  pack_state_related fun k => Eval.fitsMul ha (hx k)

abbrev AreaFits (a : Area (Eval p)) (b : Area ℝ) : Prop :=
  a.1.Fits b.1 ∧ a.2.Fits b.2

private theorem normalMomentum_fits {a : Area (Eval p)} {b : Area ℝ}
    {x : State (Eval p)} {u : State ℝ} (area : AreaFits a b) (hx : EulerCartesianFits x u) :
    (Mesh2D.Euler.normalMomentum x.get a).Fits (Mesh2D.Euler.normalMomentum u.get b) :=
  Eval.fitsAdd (Eval.fitsMul (hx 1) area.1) (Eval.fitsMul (hx 2) area.2)

private theorem eulerCartesianFlux_fits {gamma : Eval p} {g : ℝ} {a : Area (Eval p)} {b : Area ℝ}
    {x : State (Eval p)} {u : State ℝ} (gammaFit : gamma.Fits g) (area : AreaFits a b)
    (hx : EulerCartesianFits x u) :
    EulerCartesianFits ((intervalEulerCartesianModel gamma).flux a x) ((realEulerCartesianModel g).flux b u) := by
  have p := eulerCartesianPressure_fits gammaFit hx
  have m := normalMomentum_fits area hx
  have v := Eval.fitsDiv m (hx 0)
  apply pack_state_related
  intro k
  fin_cases k
  · exact m
  · exact Eval.fitsAdd (Eval.fitsMul (hx 1) v) (Eval.fitsMul p area.1)
  · exact Eval.fitsAdd (Eval.fitsMul (hx 2) v) (Eval.fitsMul p area.2)
  · exact Eval.fitsMul (Eval.fitsAdd (hx 3) p) v

theorem eulerCartesianSpeed_fits {gamma : Eval p} {g : ℝ} {a : Area (Eval p)} {b : Area ℝ}
    {x y : State (Eval p)} {u v : State ℝ} (gammaFit : gamma.Fits g) (area : AreaFits a b)
    (hx : EulerCartesianFits x u) (hy : EulerCartesianFits y v) :
    ((intervalEulerCartesianModel gamma).speed a x y).Fits ((realEulerCartesianModel g).speed b u v) := by
  have length := evalSqrt_fits (Eval.fitsAdd (Eval.fitsMul area.1 area.1) (Eval.fitsMul area.2 area.2))
  have endpoint {q : State (Eval p)} {r : State ℝ} (held : EulerCartesianFits q r) :=
    Eval.fitsAdd (Eval.fitsAbs (Eval.fitsDiv (normalMomentum_fits area held) (held 0)))
      (Eval.fitsMul (evalSqrt_fits (Eval.fitsDiv (Eval.fitsMul gammaFit (eulerCartesianPressure_fits gammaFit held))
        (held 0))) length)
  exact Eval.fitsMax (endpoint hx) (endpoint hy)

theorem eulerCartesianTransfer_fits {gamma : Eval p} {g : ℝ} {a : Area (Eval p)} {b : Area ℝ}
    {x y : State (Eval p)} {u v : State ℝ} (gammaFit : gamma.Fits g) (area : AreaFits a b)
    (hx : EulerCartesianFits x u) (hy : EulerCartesianFits y v) :
    EulerCartesianFits (rusanov (intervalEulerCartesianModel gamma) (1 / 2) a x y)
      (rusanov (realEulerCartesianModel g) (1 / 2) b u v) := by
  let l := intervalEulerCartesianModel gamma
  let r := realEulerCartesianModel g
  have half : ((1 : Eval p) / 2).Fits (1 / 2 : ℝ) := Eval.fitsDiv (evalNat_fits 1) (evalNat_fits 2)
  exact eulerCartesianSub_fits gamma g
    (eulerCartesianScale_fits gamma g half (eulerCartesianAdd_fits gamma g
      (eulerCartesianFlux_fits gammaFit area hx) (eulerCartesianFlux_fits gammaFit area hy)))
    (eulerCartesianScale_fits gamma g (Eval.fitsMul (eulerCartesianSpeed_fits gammaFit area hx hy) half)
      (eulerCartesianSub_fits gamma g hy hx))

end CFDLean.Exec.FV.Contracts.Multidimensional
