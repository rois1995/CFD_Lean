import CFDLean.Exec.FV.Contracts.HighOrderBinary64.IntervalStages

namespace CFDLean.Exec.FV.Contracts.HighOrderBinary64

open E1.Interval FV1D.Compatibility
open scoped CFDLean.Exec.E1.Interval

variable {p : Nat}

local instance (n : Nat) : OfNat (Eval p) n where
  ofNat := ⟨round p (n : ℚ) (n : ℚ)⟩

private theorem zero_fits : (0 : Eval p).Fits (0 : ℝ) := by
  change (Eval.mk (p := p) (round p 0 0)).Fits (0 : ℝ)
  simpa only [Rat.cast_zero] using Eval.fitsConstant p 0

private theorem one_fits : (1 : Eval p).Fits (1 : ℝ) := by
  change (Eval.mk (p := p) (round p 1 1)).Fits (1 : ℝ)
  simpa only [Rat.cast_one] using Eval.fitsConstant p 1

private theorem two_fits : (2 : Eval p).Fits (2 : ℝ) := by
  change (Eval.mk (p := p) (round p 2 2)).Fits (2 : ℝ)
  simpa only [Rat.cast_ofNat] using Eval.fitsConstant p 2

private theorem three_fits : (3 : Eval p).Fits (3 : ℝ) := by
  change (Eval.mk (p := p) (round p 3 3)).Fits (3 : ℝ)
  simpa only [Rat.cast_ofNat] using Eval.fitsConstant p 3

private theorem ten_fits : (10 : Eval p).Fits (10 : ℝ) := by
  change (Eval.mk (p := p) (round p 10 10)).Fits (10 : ℝ)
  simpa only [Rat.cast_ofNat] using Eval.fitsConstant p 10

private theorem twelve_fits : (12 : Eval p).Fits (12 : ℝ) := by
  change (Eval.mk (p := p) (round p 12 12)).Fits (12 : ℝ)
  simpa only [Rat.cast_ofNat] using Eval.fitsConstant p 12

private theorem thirteen_fits : (13 : Eval p).Fits (13 : ℝ) := by
  change (Eval.mk (p := p) (round p 13 13)).Fits (13 : ℝ)
  simpa only [Rat.cast_ofNat] using Eval.fitsConstant p 13

private def PairFits (x : Eval p × Eval p) (u : ℝ × ℝ) : Prop :=
  x.1.Fits u.1 ∧ x.2.Fits u.2

private def TripleFits (x : Eval p × Eval p × Eval p) (u : ℝ × ℝ × ℝ) : Prop :=
  x.1.Fits u.1 ∧ x.2.1.Fits u.2.1 ∧ x.2.2.Fits u.2.2

private theorem candidate_fits {ell m r z xl xm xr : Eval p} {a b c d u v w : ℝ}
    (hell : ell.Fits a) (hm : m.Fits b) (hr : r.Fits c) (hz : z.Fits d)
    (hl : xl.Fits u) (hc : xm.Fits v) (hh : xr.Fits w) :
    PairFits (GradedWeno.candidate ell m r z xl xm xr) (GradedWeno.candidate a b c d u v w) := by
  have backward := Eval.fitsDiv (Eval.fitsMul two_fits (Eval.fitsSub hc hl)) (Eval.fitsAdd hell hm)
  have forward := Eval.fitsDiv (Eval.fitsMul two_fits (Eval.fitsSub hh hc)) (Eval.fitsAdd hm hr)
  have curvature := Eval.fitsDiv (Eval.fitsMul three_fits (Eval.fitsSub forward backward))
    (Eval.fitsMul two_fits (Eval.fitsAdd (Eval.fitsAdd hell hm) hr))
  have gradient := Eval.fitsAdd backward (Eval.fitsDiv
    (Eval.fitsMul curvature (Eval.fitsAdd (Eval.fitsMul two_fits hell) hm)) three_fits)
  have half := Eval.fitsDiv (one_fits (p := p)) two_fits
  have offset := Eval.fitsAdd hz half
  have middleGradient := Eval.fitsAdd gradient (Eval.fitsMul (Eval.fitsMul two_fits curvature) hz)
  exact ⟨Eval.fitsAdd (Eval.fitsAdd hc (Eval.fitsMul gradient offset))
      (Eval.fitsMul curvature (Eval.fitsSub (Eval.fitsMul offset offset)
        (Eval.fitsDiv (Eval.fitsMul hm hm) twelve_fits))),
    Eval.fitsAdd (Eval.fitsMul middleGradient middleGradient)
      (Eval.fitsMul (Eval.fitsMul (Eval.fitsDiv thirteen_fits three_fits) curvature) curvature)⟩

private theorem ideal_fits {a b c d : Eval p} {u v w z : ℝ}
    (ha : a.Fits u) (hb : b.Fits v) (hc : c.Fits w) (hd : d.Fits z) :
    TripleFits (GradedWeno.ideal a b c d) (GradedWeno.ideal u v w z) := by
  have left := Eval.fitsAdd (Eval.fitsAdd ha hb) one_fits
  have right := Eval.fitsAdd hc hd
  have total := Eval.fitsAdd left right
  have first := Eval.fitsDiv (Eval.fitsMul ten_fits right) total
  have second := Eval.fitsDiv (Eval.fitsMul ten_fits left) total
  have leftDenominator := Eval.fitsAdd left hc
  have rightDenominator := Eval.fitsAdd (Eval.fitsAdd hb one_fits) right
  exact ⟨Eval.fitsDiv (Eval.fitsMul first hc) leftDenominator,
    Eval.fitsAdd (Eval.fitsDiv (Eval.fitsMul first left) leftDenominator)
      (Eval.fitsDiv (Eval.fitsMul second right) rightDenominator),
    Eval.fitsDiv (Eval.fitsMul second (Eval.fitsAdd hb one_fits)) rightDenominator⟩

private theorem blend_fits {epsilon : Eval p} {regularization : ℝ}
    {weights : Eval p × Eval p × Eval p} {l c r : Eval p × Eval p}
    {realWeights : ℝ × ℝ × ℝ} {a b d : ℝ × ℝ}
    (he : epsilon.Fits regularization) (hWeights : TripleFits weights realWeights)
    (hLeft : PairFits l a) (hCenter : PairFits c b) (hRight : PairFits r d) :
    (GradedWeno.blend epsilon weights l c r).Fits (GradedWeno.blend regularization realWeights a b d) := by
  obtain ⟨hw1, hw2, hw3⟩ := hWeights
  obtain ⟨hl1, hl2⟩ := hLeft
  obtain ⟨hc1, hc2⟩ := hCenter
  obtain ⟨hr1, hr2⟩ := hRight
  have weight {w beta : Eval p} {v smoothness : ℝ} (hw : w.Fits v) (hb : beta.Fits smoothness) :
      (w / ((epsilon + beta) * (epsilon + beta))).Fits
        (v / ((regularization + smoothness) * (regularization + smoothness))) :=
    let shift := Eval.fitsAdd he hb
    Eval.fitsDiv hw (Eval.fitsMul shift shift)
  have first := weight hw1 hl2
  have middle := weight hw2 hc2
  have last := weight hw3 hr2
  exact Eval.fitsDiv (Eval.fitsAdd (Eval.fitsAdd (Eval.fitsMul first hl1) (Eval.fitsMul middle hc1))
    (Eval.fitsMul last hr1)) (Eval.fitsAdd (Eval.fitsAdd first middle) last)

private structure StencilFits (box : GradedWeno.Stencil (Eval p)) (real : GradedWeno.Stencil ℝ) : Prop where
  farLeft : box.farLeft.Fits real.farLeft
  left : box.left.Fits real.left
  center : box.center.Fits real.center
  right : box.right.Fits real.right
  farRight : box.farRight.Fits real.farRight

/-- The selected WENO edge uses the shared candidate, ideal-weight and normalization operations. -/
private theorem wenoEdge_fits {epsilon : Eval p} {regularization : ℝ} {w u : GradedWeno.Stencil (Eval p)}
    {a b : GradedWeno.Stencil ℝ} (he : epsilon.Fits regularization)
    (width : StencilFits w a) (input : StencilFits u b) :
    (GradedWeno.edge epsilon w u).Fits (GradedWeno.edge regularization a b) := by
  have hw1 := Eval.fitsDiv width.farLeft width.center
  have hw2 := Eval.fitsDiv width.left width.center
  have hw4 := Eval.fitsDiv width.right width.center
  have hw5 := Eval.fitsDiv width.farRight width.center
  unfold GradedWeno.edge
  apply blend_fits he (ideal_fits hw1 hw2 hw4 hw5)
  · exact candidate_fits hw1 hw2 one_fits
      (Eval.fitsDiv (Eval.fitsAdd hw2 one_fits) two_fits) input.farLeft input.left input.center
  · exact candidate_fits hw2 one_fits hw4 zero_fits input.left input.center input.right
  · exact candidate_fits one_fits hw4 hw5
      (Eval.fitsDiv (Eval.fitsSub zero_fits (Eval.fitsAdd one_fits hw4)) two_fits)
      input.center input.right input.farRight

private theorem gather_fits {n : Nat} {w : Fin n → Eval p} {u : Fin n → ℝ}
    (h : ∀ i, (w i).Fits (u i)) (prev next : Fin n → Fin n) (i : Fin n) :
    StencilFits (GradedWeno.gather prev next w i) (GradedWeno.gather prev next u i) :=
  ⟨h _, h _, h _, h _, h _⟩

/-- Export the existing edge enclosure for two related periodic stencil views. -/
theorem periodicWenoEdge_fits {n : Nat} {epsilon : Eval p} {regularization : ℝ}
    {w u : Fin n → Eval p} {a b : Fin n → ℝ} (he : epsilon.Fits regularization)
    (hw : ∀ i, (w i).Fits (a i)) (hu : ∀ i, (u i).Fits (b i)) (prev next : Fin n → Fin n) (i : Fin n) :
    (GradedWeno.edge epsilon (GradedWeno.gather prev next w i) (GradedWeno.gather prev next u i)).Fits
      (GradedWeno.edge regularization (GradedWeno.gather prev next a i) (GradedWeno.gather prev next b i)) :=
  wenoEdge_fits he (gather_fits hw prev next i) (gather_fits hu prev next i)

/-- Expose the normal edge relation for Cartesian WENO, on the uniform unit-width stencil. -/
theorem uniformWenoEdge_fits {n : Nat} {epsilon : Eval p} {regularization : ℝ}
    {u : Fin n → Eval p} {v : Fin n → ℝ} (he : epsilon.Fits regularization)
    (hu : ∀ i, (u i).Fits (v i)) (prev next : Fin n → Fin n) (i : Fin n) :
    (GradedWeno.edge epsilon ⟨1, 1, 1, 1, 1⟩ (GradedWeno.gather prev next u i)).Fits
      (GradedWeno.edge regularization ⟨1, 1, 1, 1, 1⟩ (GradedWeno.gather prev next v i)) :=
  wenoEdge_fits he ⟨one_fits, one_fits, one_fits, one_fits, one_fits⟩ (gather_fits hu prev next i)

private theorem wenoCell_fits {n m : Nat} (size : n = m)
    {epsilon : Eval p} {regularization : ℝ} {w u : Fin n → Eval p} {a v : Fin m → ℝ}
    (he : epsilon.Fits regularization) (hw : ∀ i, (w i).Fits (a (Fin.cast size i)))
    (hu : ∀ i, (u i).Fits (v (Fin.cast size i))) (i : Fin n) :
    PairFits (wenoCell epsilon w u i) (wenoCell regularization a v (Fin.cast size i)) := by
  subst m
  exact ⟨wenoEdge_fits he (gather_fits hw nextIdx prevIdx i) (gather_fits hu nextIdx prevIdx i),
    wenoEdge_fits he (gather_fits hw prevIdx nextIdx i) (gather_fits hu prevIdx nextIdx i)⟩

/-- Both endpoints of the shared periodic WENO cell in their native order. -/
theorem periodicWenoCell_fits {n m : Nat} (size : n = m)
    {epsilon : Eval p} {regularization : ℝ} {w u : Fin n → Eval p} {a v : Fin m → ℝ}
    (he : epsilon.Fits regularization) (hw : ∀ i, (w i).Fits (a (Fin.cast size i)))
    (hu : ∀ i, (u i).Fits (v (Fin.cast size i))) (i : Fin n) :
    ((wenoCell epsilon w u i).1).Fits (wenoCell regularization a v (Fin.cast size i)).1 ∧
    ((wenoCell epsilon w u i).2).Fits (wenoCell regularization a v (Fin.cast size i)).2 := by
  obtain ⟨l, r⟩ := wenoCell_fits size he hw hu i
  exact ⟨l, r⟩

private theorem uniformWidth_fits {width : Eval p} {dx : ℝ} (related : width.Fits dx) (cells i : Nat) :
    (widthAt ((FV1D.MeshOption.uniform width).toWidths cells) i).Fits
      (widthAt ((FV1D.MeshOption.uniform dx).toWidths cells) i) := by
  by_cases h : i < cells
  · simpa [FV1D.MeshOption.toWidths, widthAt, Array.getD, h] using related
  · simpa [FV1D.MeshOption.toWidths, widthAt, Array.getD, h] using zero_fits (p := p)

private theorem transfer_fits {x y : Eval p} {u v : ℝ} (hx : x.Fits u) (hy : y.Fits v) :
    (FV.rusanov (FV1D.burgers.toShared x (fun _ => true)) Scalar.half () x y).Fits
      (FV.rusanov (FV1D.burgers.toShared u (fun _ => true)) Scalar.half () u v) := by
  have half : (Scalar.half : Eval p).Fits (Scalar.half : ℝ) := by
    change (Eval.mk (p := p) (round p (1/2) (1/2))).Fits (1/2 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Eval.fitsConstant p (1/2)
  have two : (Scalar.two : Eval p).Fits (Scalar.two : ℝ) := by
    exact two_fits
  exact Eval.fitsSub (Eval.fitsMul half (Eval.fitsAdd (Eval.fitsDiv (Eval.fitsMul hx hx) two)
    (Eval.fitsDiv (Eval.fitsMul hy hy) two))) (Eval.fitsMul
      (Eval.fitsMul (Eval.fitsMax (Eval.fitsAbs hx) (Eval.fitsAbs hy)) half) (Eval.fitsSub hy hx))

private theorem cast_prev {n m : Nat} (h : n = m) (i : Fin n) :
    Fin.cast h (prevIdx i) = prevIdx (Fin.cast h i) := by subst m; rfl

private theorem cast_next {n m : Nat} (h : n = m) (i : Fin n) :
    Fin.cast h (nextIdx i) = nextIdx (Fin.cast h i) := by subst m; rfl

private theorem wenoForward_fits {epsilon width dt : Eval p} {regularization dx step : ℝ}
    {u : IntervalState p} {v : Array ℝ} (he : epsilon.Fits regularization) (hw : width.Fits dx)
    (ht : dt.Fits step) (initial : EvalArray u v) (cells : Nat) :
    EvalArray (burgersWenoProfile epsilon dt ((FV1D.MeshOption.uniform width).toWidths cells) u)
      (burgersWenoProfile regularization step ((FV1D.MeshOption.uniform dx).toWidths cells) v) := by
  rw [← burgersWenoStep_eqGeneric, ← burgersWenoStep_eqGeneric]
  let wl := fun i : Fin u.size => widthAt ((FV1D.MeshOption.uniform width).toWidths cells) i.val
  let wr := fun i : Fin v.size => widthAt ((FV1D.MeshOption.uniform dx).toWidths cells) i.val
  let a := fun i : Fin u.size => u[i]
  let b := fun i : Fin v.size => v[i]
  have state (i : Fin u.size) : (a i).Fits (b (Fin.cast initial.size_eq i)) :=
    initial.cell i.val i.isLt (Fin.cast initial.size_eq i).isLt
  have volume (i : Fin u.size) : (wl i).Fits (wr (Fin.cast initial.size_eq i)) :=
    uniformWidth_fits hw cells i.val
  let left := wenoCell epsilon wl a
  let right := wenoCell regularization wr b
  have endpoints (i : Fin u.size) : PairFits (left i) (right (Fin.cast initial.size_eq i)) :=
    wenoCell_fits initial.size_eq he volume state i
  let face (i : Fin u.size) :=
    FV.rusanov (FV1D.burgers.toShared (left i).2 (fun _ => true)) Scalar.half () (left i).2 (left (nextIdx i)).1
  let referenceFace (i : Fin v.size) :=
    FV.rusanov (FV1D.burgers.toShared (right i).2 (fun _ => true)) Scalar.half () (right i).2 (right (nextIdx i)).1
  have faceFits (i : Fin u.size) : (face i).Fits (referenceFace (Fin.cast initial.size_eq i)) := by
    have next := (endpoints (nextIdx i)).1
    rw [cast_next] at next
    exact transfer_fits (endpoints i).2 next
  unfold burgersWenoStep
  rw [reconstructedStep_eq_components, reconstructedStep_eq_components]
  refine ⟨by simpa using initial.size_eq, ?_⟩
  intro j hj hk
  simp only [Array.size_ofFn] at hj hk
  let i : Fin u.size := ⟨j, hj⟩
  have previous := faceFits (prevIdx i)
  rw [cast_prev] at previous
  have updated := Eval.fitsSub (state i) (Eval.fitsMul (Eval.fitsDiv ht (volume i))
    (Eval.fitsSub (faceFits i) previous))
  simp only [Array.getElem_ofFn, Fin.getElem_fin, _root_.Vector.getElem_ofFn]
  let q := Fin.cast initial.size_eq i
  change (a i - dt / wl i * (face i - face (prevIdx i))).Fits
    (b q - step / wr q * (referenceFace q - referenceFace (prevIdx q)))
  exact updated

/-- The arithmetic error in any consumed WENO division propagates to the checked output. -/
def wenoIntervalFE {p : Nat} (epsilon width dt : Eval p) (cells : Nat) (before : StageAudit p) : IntervalAction p :=
  fun label state => do
    before label state
    return burgersWenoProfile epsilon dt ((FV1D.MeshOption.uniform width).toWidths cells) state

private def wenoIntervalFEIndexed {p : Nat} (epsilon width dt : Eval p) (cells : Nat)
    (before : StageAudit p) : IntervalAction p :=
  let widths := (FV1D.MeshOption.uniform width).toWidths cells
  fun label state => do
    before label state
    let cellWidth (i : Fin state.size) := widthAt widths i.val
    return Periodic1D.advanceIndexedArray .fv1d cellWidth 1 legacyBurgers (scalarComponents (Eval p))
      (Periodic1D.wenoJS5 epsilon) (fun i => #[i]) Scalar.half 0 dt (fun i => state[i])

/-- Compile the interval FE action through the same materialized traces and faces as the native driver. -/
@[csimp] theorem wenoIntervalFE_compiled : @wenoIntervalFE = @wenoIntervalFEIndexed := by
  funext p epsilon width dt cells before label state
  simp only [wenoIntervalFE, wenoIntervalFEIndexed, Periodic1D.advanceIndexedArray_eq, burgersWenoProfile]
  rfl

theorem weno_stages_related {p : Nat} {epsilon dx dt : Eval p} {regularization width step : ℝ}
    {initial : IntervalState p} {real : Array ℝ} {out : _root_.Vector (IntervalState p) 6}
    {before after : StageAudit p} (hEpsilon : epsilon.Fits regularization)
    (hWidth : dx.Fits width) (hStep : dt.Fits step) (hInitial : EvalArray initial real)
    (success : intervalStages (wenoIntervalFE epsilon dx dt initial.size before) after initial = .ok out)
    (slot : Fin 6) : EvalArray out[slot] (stages .wenoJS5 regularization width step real)[slot] := by
  apply intervalStages_cover hInitial _ success slot
  intro label input reference result hInput hResult
  cases hBefore : before label input with
  | error e => simp [wenoIntervalFE, hBefore, bind, Except.bind] at hResult
  | ok checked =>
    simp only [wenoIntervalFE, hBefore, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hResult
    cases hResult
    simp only [Method.forward, ← hInitial.size_eq]
    exact wenoForward_fits hEpsilon hWidth hStep hInput initial.size

/-- A finite collected stage encloses the real shared WENO-JS5 state. -/
theorem weno_stage_cover {p : Nat} {epsilon dx dt : Eval p} {regularization width step : ℝ}
    {initial : IntervalState p} {real : Array ℝ} {out : _root_.Vector (IntervalState p) 6}
    {before after : StageAudit p} {box : Array E1.Interval.Dyadic}
    (hEpsilon : epsilon.Fits regularization) (hWidth : dx.Fits width) (hStep : dt.Fits step)
    (hInitial : EvalArray initial real)
    (success : intervalStages (wenoIntervalFE epsilon dx dt initial.size before) after initial = .ok out)
    (slot : Fin 6) (collected : collect out[slot] = .ok box) :
    Enclosed box (stages .wenoJS5 regularization width step real)[slot] :=
  collect_sound (weno_stages_related hEpsilon hWidth hStep hInitial success slot) collected

end CFDLean.Exec.FV.Contracts.HighOrderBinary64
