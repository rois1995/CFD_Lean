import CFDLean.Exec.E1.DyadicRelation
import CFDLean.Exec.FV.TableauRelation
import FV1DDriverStages

/-! The shared SSPRK3 slots and their outward arithmetic coefficients. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.E1.Interval
open CFDLean.Exec.Scalar (quarter threeQuarters third twoThirds)

def stages {α X : Type} [Scalar α] (forward : X → X) (blend : α → X → α → X → X) (u : X) :
    _root_.Vector X 6 :=
  runTableau.evaluate (M := Id) (ssprk3Tableau (0 : α)) (T := Unit)
    (fun _ _ _ => ()) (fun _ _ _ => forward) (fun _ => blend) () () u 5 (Nat.le_refl 5)

theorem stages_last {α X : Type} [Scalar α] (forward : X → X) (blend : α → X → α → X → X) (u : X) :
    (stages forward blend u)[5] = FV1DDriver.observedStep (M := Id) .ssprk3 (fun _ _ => ()) forward blend u := by
  rw [FV1DDriver.observedStep_eq_legacy]
  rfl

def auditedStages {ε X : Type} {p : Nat} (forward : Fin 5 → X → Except ε X)
    (blend : Fin 5 → Eval p → X → Eval p → X → Except ε X) (u : X) : Except ε (_root_.Vector X 6) :=
  runTableau.evaluate (M := Except ε) (ssprk3Tableau (0 : Eval p)) (T := Unit)
    (fun _ _ _ => ()) (fun label _ _ => forward label) blend () () u 5 (Nat.le_refl 5)

theorem auditedStages_related {ε X Y : Type} {p : Nat}
    {forward : Fin 5 → X → Except ε X} {blend : Fin 5 → Eval p → X → Eval p → X → Except ε X}
    (exactForward : Y → Y) (exactBlend : ℝ → Y → ℝ → Y → Y) (rel : X → Y → Prop)
    {u : X} {v : Y} (initial : rel u v)
    (step : ∀ {label input reference out}, rel input reference → forward label input = .ok out →
      rel out (exactForward reference))
    (mix : ∀ {label a b c d left right x y out}, a.Fits c → b.Fits d → rel left x → rel right y →
      blend label a left b right = .ok out → rel out (exactBlend c x d y))
    {out : _root_.Vector X 6} (success : auditedStages forward blend u = .ok out) (slot : Fin 6) :
    rel out[slot] (stages exactForward exactBlend v)[slot] := by
  have hQuarter : (quarter : Eval p).Fits (quarter : ℝ) := by
    change (Eval.mk (p := p) (round p (1/4) (1/4))).Fits (1/4 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Eval.fitsConstant p (1/4)
  have hThreeQuarters : (threeQuarters : Eval p).Fits (threeQuarters : ℝ) := by
    change (Eval.mk (p := p) (round p (3/4) (3/4))).Fits (3/4 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using Eval.fitsConstant p (3/4)
  have hThird : (third : Eval p).Fits (third : ℝ) := by
    change (Eval.mk (p := p) (round p (1/3) (1/3))).Fits (1/3 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Eval.fitsConstant p (1/3)
  have hTwoThirds : (twoThirds : Eval p).Fits (twoThirds : ℝ) := by
    change (Eval.mk (p := p) (round p (2/3) (2/3))).Fits (2/3 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using Eval.fitsConstant p (2/3)
  exact evaluateTableau_except_related (T := Unit) (U := Unit)
    (ssprk3Tableau (0 : Eval p)) (ssprk3Tableau (@Zero.zero ℝ Scalar.toZero))
    (fun _ _ _ => ()) (fun _ _ _ => ())
    (fun label _ _ => forward label) (fun _ _ _ => exactForward)
    blend (fun _ => exactBlend) () () () () u v rel initial (by
      intro k hl _ _ _ slots
      change k < 5 at hl
      have label : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases label with rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, fun _ => step (slots 0)⟩
      · exact ⟨rfl, fun _ => step (slots 1)⟩
      · exact ⟨rfl, rfl, fun _ => mix hThreeQuarters hQuarter (slots 0) (slots 2)⟩
      · exact ⟨rfl, fun _ => step (slots 3)⟩
      · exact ⟨rfl, rfl, fun _ => mix hThird hTwoThirds (slots 0) (slots 4)⟩)
    5 (Nat.le_refl 5) (Nat.le_refl 5) out success slot

end CFDLean.Exec.FV.Contracts.Multidimensional
