import CFDLean.Exec.E1.DyadicRelation
import CFDLean.Exec.FV.KernelRelation
import CFDLean.Exec.FV.SpatialCompatibility
import CFDLean.Exec.FV.TableauRelation

namespace CFDLean.Exec.E1.Interval

open CFDLean.Exec CFDLean.Exec.FV CFDLean.Exec.FV1D.Compatibility

variable {p : Nat}

private theorem burgersTransfer_related {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (Scalar.rusanov x y).Fits (Scalar.rusanov a b) := by
  have two : (Scalar.two : Eval p).Fits (Scalar.two : ℝ) := by
    change (Eval.mk (p := p) (round p 2 2)).Fits (2 : ℝ)
    simpa only [Rat.cast_ofNat] using Eval.fitsConstant p 2
  have flux {z : Eval p} {w : ℝ} (h : z.Fits w) :
      (Scalar.burgersFlux z).Fits (Scalar.burgersFlux w) :=
    Eval.fitsDiv (Eval.fitsMul h h) two
  exact Eval.fitsSub (Eval.fitsDiv (Eval.fitsAdd (flux hx) (flux hy)) two)
    (Eval.fitsMul (Eval.fitsDiv (Eval.fitsMax (Eval.fitsAbs hx) (Eval.fitsAbs hy)) two)
      (Eval.fitsSub hy hx))

theorem periodicBurgersReconstruction_related {n m : Nat}
    (size : n = m) (dx dt : Eval p) (a b : ℝ)
    (u : Fin n → Eval p) (v : Fin m → ℝ)
    (width : dx.Fits a) (step : dt.Fits b)
    (left : ScalarReconstruction (Periodic1D.mesh (fun _ : Fin n => dx) 0))
    (right : ScalarReconstruction (Periodic1D.mesh (fun _ : Fin m => a) 0))
    (stencilL : Fin n → Array (Fin n)) (stencilR : Fin m → Array (Fin m))
    (related : ∀ i, (u i).Fits (v (Fin.cast size i)))
    (reconstruct : ∀ (i : Fin n) (side : Bool), (left u i (i, side)).Fits
      (right v (Fin.cast size i) (Fin.cast size i, side))) (i : Fin n) :
    (Internal.periodicStep .uniformBurgers (fun _ => dx) 0 legacyBurgers (scalarComponents (Eval p))
      left stencilL Scalar.half 0 dt u i).Fits
    (Internal.periodicStep .uniformBurgers (fun _ => a) 0 legacyBurgers (scalarComponents ℝ)
      right stencilR Scalar.half 0 b v (Fin.cast size i)) := by
  subst m
  let meshL := Periodic1D.mesh (fun _ : Fin n => dx) 0
  let meshR := Periodic1D.mesh (fun _ : Fin n => a) 0
  let tracesL := lift (m := meshL) legacyBurgers (scalarComponents (Eval p)) left stencilL
    (Periodic1D.cellIndex (fun _ => dx) 0) (Periodic1D.incidenceIndex (fun _ => dx) 0) u
  let tracesR := lift (m := meshR) legacyBurgers (scalarComponents ℝ) right stencilR
    (Periodic1D.cellIndex (fun _ => a) 0) (Periodic1D.incidenceIndex (fun _ => a) 0) v
  have hTrace (j : Fin n × Bool) : (tracesL j).Fits (tracesR j) := by
    refine lift_related (m := meshL) (n := meshR) (rel := Eval.Fits)
      legacyBurgers legacyBurgers (scalarComponents (Eval p)) (scalarComponents ℝ)
      left right stencilL stencilR
      (Periodic1D.cellIndex (fun _ => dx) 0) (Periodic1D.cellIndex (fun _ => a) 0)
      (Periodic1D.incidenceIndex (fun _ => dx) 0) (Periodic1D.incidenceIndex (fun _ => a) 0)
      u v id ?_ j
    intro k
    have traceL := lift_apply (m := meshL) legacyBurgers (scalarComponents (Eval p)) left
      stencilL (Periodic1D.cellIndex (fun _ => dx) 0)
      (Periodic1D.incidenceIndex (fun _ => dx) 0) u k
    have traceR := lift_apply (m := meshR) legacyBurgers (scalarComponents ℝ) right
      stencilR (Periodic1D.cellIndex (fun _ => a) 0)
      (Periodic1D.incidenceIndex (fun _ => a) 0) v k
    simp only [id_eq]
    rw [← traceL, ← traceR, lift_scalar _ _ _ _ _ _ _ rfl rfl, lift_scalar _ _ _ _ _ _ _ rfl rfl]
    exact reconstruct k.1 k.2
  let fluxL := Internal.rusanovProfile .uniformBurgers legacyBurgers
    (scalarComponents (Eval p)) Scalar.half
  let fluxR := Internal.rusanovProfile .uniformBurgers legacyBurgers (scalarComponents ℝ) Scalar.half
  let extL : ExteriorTrace (Eval p) meshL (Eval p) := fun _ _ tag _ => nomatch tag
  let extR : ExteriorTrace ℝ meshR ℝ := fun _ _ tag _ => nomatch tag
  have hFace (j : Fin n) :
      (transfers (m := meshL) fluxL extL 0 tracesL j).Fits
        (transfers (m := meshR) fluxR extR 0 tracesR j) := by
    apply transfers_related (m := meshL) (n := meshR) (rel := Eval.Fits)
      (alignIncidence := id) (alignBoundary := id) <;> try rfl
    · exact hTrace
    · intro tag
      exact tag.elim
    · intro x a' y b' hx hy
      exact burgersTransfer_related hx hy
  unfold Internal.periodicStep
  apply advanceUniformScalar_related (m := meshL) (n := meshR) (scalar := Eval.Fits)
  · exact related i
  · simp only [Internal.periodicOperator, Internal.fvResidualProfile, fvOperator, Internal.assemble,
      Periodic1D.gather_apply]
    exact Eval.fitsSub (hFace i) (hFace (prevIdx i))
  · exact step
  · exact Eval.fitsNeg
  · exact fun h => Eval.fitsDiv h width
  · exact Eval.fitsMul
  · exact Eval.fitsAdd

theorem uniformBurgersFirstOrder_related {dx dt : Eval p} {a b : ℝ}
    {xs : Array (Eval p)} {ys : Array ℝ} (width : dx.Fits a) (step : dt.Fits b)
    (input : EvalArray xs ys) :
    EvalArray (uniformBurgersFirstOrder dx dt xs) (uniformBurgersFirstOrder a b ys) := by
  refine ⟨by simpa [uniformBurgersFirstOrder] using input.size_eq, ?_⟩
  intro i hi hj
  simp only [uniformBurgersFirstOrder, Array.size_ofFn, Array.getElem_ofFn] at hi hj ⊢
  exact periodicBurgersReconstruction_related input.size_eq dx dt a b (fun j => xs[j])
    (fun j => ys[j]) width step firstOrder firstOrder (fun j => #[j]) (fun j => #[j])
    (fun j => input.cell j.val j.isLt (Fin.cast input.size_eq j).isLt)
    (fun j _ => input.cell j.val j.isLt (Fin.cast input.size_eq j).isLt) ⟨i, hi⟩

theorem intervalBlend_related {a b : Eval p} {c d : ℝ}
    {xs ys : Array (Eval p)} {us vs : Array ℝ}
    (left : a.Fits c) (right : b.Fits d) (x : EvalArray xs us) (y : EvalArray ys vs) :
    EvalArray (axpby a xs b ys) (axpby c us d vs) := by
  refine ⟨by simp [axpby, x.size_eq, y.size_eq], ?_⟩
  intro i hi hj
  simp only [axpby, Array.size_zipWith, Nat.lt_min] at hi hj
  simpa only [axpby, Array.getElem_zipWith] using
    Eval.fitsAdd (Eval.fitsMul left (x.cell i hi.1 hj.1)) (Eval.fitsMul right (y.cell i hi.2 hj.2))

theorem uniformBurgersSSPRK3_related {dx dt : Eval p} {a b : ℝ}
    {xs : Array (Eval p)} {ys : Array ℝ} (width : dx.Fits a) (step : dt.Fits b)
    (input : EvalArray xs ys) :
    EvalArray (runLegacySchedule .ssprk3 (uniformBurgersFirstOrder dx dt) axpby xs)
      (runLegacySchedule .ssprk3 (uniformBurgersFirstOrder a b) axpby ys) := by
  have quarter : (Scalar.quarter : Eval p).Fits (Scalar.quarter : ℝ) := by
    change (Eval.mk (p := p) (round p (1/4) (1/4))).Fits (1/4 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Eval.fitsConstant p (1/4)
  have threeQuarters : (Scalar.threeQuarters : Eval p).Fits (Scalar.threeQuarters : ℝ) := by
    change (Eval.mk (p := p) (round p (3/4) (3/4))).Fits (3/4 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using Eval.fitsConstant p (3/4)
  have third : (Scalar.third : Eval p).Fits (Scalar.third : ℝ) := by
    change (Eval.mk (p := p) (round p (1/3) (1/3))).Fits (1/3 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Eval.fitsConstant p (1/3)
  have twoThirds : (Scalar.twoThirds : Eval p).Fits (Scalar.twoThirds : ℝ) := by
    change (Eval.mk (p := p) (round p (2/3) (2/3))).Fits (2/3 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using Eval.fitsConstant p (2/3)
  exact evaluateTableau_related (T := Unit) (U := Unit)
    (ssprk3Tableau (0 : Eval p)) (ssprk3Tableau (0 : ℝ))
    (fun _ _ _ => ()) (fun _ _ _ => ())
    (fun _ _ _ => uniformBurgersFirstOrder dx dt) (fun _ _ _ => uniformBurgersFirstOrder a b)
    (fun _ => axpby) (fun _ => axpby) () () () () xs ys EvalArray input (by
      intro k hl _ left right slots
      change k < 5 at hl
      have label : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases label with rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, uniformBurgersFirstOrder_related width step (slots 0)⟩
      · exact ⟨rfl, uniformBurgersFirstOrder_related width step (slots 1)⟩
      · exact ⟨rfl, rfl, intervalBlend_related threeQuarters quarter (slots 0) (slots 2)⟩
      · exact ⟨rfl, uniformBurgersFirstOrder_related width step (slots 3)⟩
      · exact ⟨rfl, rfl, intervalBlend_related third twoThirds (slots 0) (slots 4)⟩)
    5 (Nat.le_refl _) (Nat.le_refl _) 5

end CFDLean.Exec.E1.Interval
