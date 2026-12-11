import CFDLean.Exec.FV.Contracts.APriori
import CFDLean.Exec.FV.Contracts.DyadicEvidence
import CFDLean.Exec.Kernel
import CFDLeanFP.BurgersFE.Trace
import CFDLeanFP.Binary64.Overflow
import CFDLeanFP.Binary64.StandardModel

namespace CFDLeanFP.BurgersFE

open CFDLean.Exec E1 FV1D.Compatibility CFDLean.Exec.FV.Contracts.APriori

private theorem abs_add_bound (a b M N : ℚ) (ha : |a| ≤ M) (hb : |b| ≤ N) : |a+b| ≤ M+N :=
  (abs_add_le a b).trans (add_le_add ha hb)

private theorem add_perturbation {a b x y A B : ℚ} (ha : |a-x| ≤ A) (hb : |b-y| ≤ B) :
    |(a+b)-(x+y)| ≤ A+B := by
  convert abs_add_bound (a-x) (b-y) A B ha hb using 2; ring

private theorem sub_perturbation {a b x y A B : ℚ} (ha : |a-x| ≤ A) (hb : |b-y| ≤ B) :
    |(a-b)-(x-y)| ≤ A+B := by
  have hb' : |-(b-y)| ≤ B := by simpa only [abs_neg] using hb
  convert abs_add_bound (a-x) (-(b-y)) A B ha hb' using 2; ring

private theorem product_perturbation {a b x y M N A B : ℚ}
    (hx : |x| ≤ M) (hy : |y| ≤ N) (ha : |a-x| ≤ A) (hb : |b-y| ≤ B) :
    |a*b-x*y| ≤ M*B+N*A+A*B := by
  have product {s t u v : ℚ} (hs : |s| ≤ u) (ht : |t| ≤ v) : |s*t| ≤ u*v := by
    rw [abs_mul]
    exact mul_le_mul hs ht (abs_nonneg _) ((abs_nonneg _).trans hs)
  rw [show a*b-x*y = (x*(b-y) + y*(a-x)) + (a-x)*(b-y) by ring]
  exact abs_add_bound _ _ _ _ (abs_add_bound _ _ _ _ (product hx hb) (product hy ha)) (product ha hb)

private theorem abs_input_bound {a x M E : ℚ} (hx : |x| ≤ M) (ha : |a-x| ≤ E) : |a| ≤ M+E := by
  convert abs_add_bound x (a-x) M E hx ha using 2; ring

/-- A safe estimated expression decodes to a finite rational close to its ideal value. -/
private def Fits (b : Bound) (word : Seen) (ideal : ℚ) : Prop :=
  b.peak ≤ maxFinite → ∃ q, Seen.value word = some q ∧ |ideal| ≤ b.magnitude ∧ |q-ideal| ≤ b.error

private theorem round_fits {m e allowance inherited approx ideal : ℚ} {w : Seen}
    (mBound : |ideal| ≤ m) (perturbation : |approx-ideal| ≤ e)
    (native : |approx| ≤ maxFinite → ∃ q, Seen.value w = some q ∧
      |q-approx| ≤ unitRoundoff * |approx| + allowance) :
    Fits (.round m e allowance inherited) w ideal := by
  intro safe
  change max inherited (m+e) ≤ maxFinite at safe
  have mag := abs_input_bound mBound perturbation
  obtain ⟨q, hq, err⟩ := native (mag.trans (le_max_right _ _ |>.trans safe))
  refine ⟨q, hq, mBound, ?_⟩
  have uPos : 0 ≤ unitRoundoff := by norm_num [unitRoundoff]
  have err' := err.trans (add_le_add (mul_le_mul_of_nonneg_left mag uPos) (le_refl allowance))
  change |q-ideal| ≤ e + unitRoundoff * (m + e) + allowance
  rw [show q-ideal = (q-approx)+(approx-ideal) by ring]
  exact (abs_add_bound _ _ _ _ err' perturbation).trans_eq (by ring)

private theorem round_safe {m e allowance inherited : ℚ} :
    (Bound.round m e allowance inherited).peak ≤ maxFinite → inherited ≤ maxFinite :=
  (le_max_left inherited (m+e)).trans

private theorem fits_input {word : Seen} {q m : ℚ} (decoded : Seen.value word = some q)
    (bound : |q| ≤ m) : Fits (.input m) word q := by
  intro _
  exact ⟨q, decoded, bound, by simp [Bound.input]⟩

private def Rounded (w : Seen) (a tolerance : ℚ) : Prop :=
  |a| ≤ maxFinite → ∃ q, Seen.value w = some q ∧
    |q-a| ≤ unitRoundoff * |a| + tolerance

private theorem sum_fits {left right : Bound} {x y : Seen} {a b : ℚ} (op : Seen → Seen → Seen)
    (exactOp : ℚ → ℚ → ℚ) (hx : Fits left x a) (hy : Fits right y b)
    (mags : |a| ≤ left.magnitude → |b| ≤ right.magnitude → |exactOp a b| ≤ left.magnitude + right.magnitude)
    (perturb : ∀ A B, |A-a| ≤ left.error → |B-b| ≤ right.error →
      |exactOp A B - exactOp a b| ≤ left.error + right.error)
    (native : ∀ A B, Seen.value x = some A → Seen.value y = some B → Rounded (op x y) (exactOp A B) 0) :
    Fits (left.sum right) (op x y) (exactOp a b) := by
  intro safe
  have inherited := round_safe safe
  obtain ⟨A, hA, ma, ea⟩ := hx ((le_max_left _ _).trans inherited)
  obtain ⟨B, hB, mb, eb⟩ := hy ((le_max_right _ _).trans inherited)
  exact round_fits (mags ma mb) (perturb A B ea eb) (native A B hA hB) safe

private theorem product_fits {left right : Bound} {x y : Seen} {a b : ℚ} (hx : Fits left x a)
    (hy : Fits right y b)
    (native : ∀ A B, Seen.value x = some A → Seen.value y = some B → Rounded (x*y) (A*B) underflowError) :
    Fits (left.product right) (x*y) (a*b) := by
  intro safe
  have inherited := round_safe safe
  obtain ⟨A, hA, ma, ea⟩ := hx ((le_max_left _ _).trans inherited)
  obtain ⟨B, hB, mb, eb⟩ := hy ((le_max_right _ _).trans inherited)
  have mags : |a*b| ≤ left.magnitude*right.magnitude := by
    rw [abs_mul]
    exact mul_le_mul ma mb (abs_nonneg _) ((abs_nonneg _).trans ma)
  exact round_fits mags (product_perturbation ma mb ea eb) (native A B hA hB) safe

private theorem quotient_fits {left : Bound} {x d : Seen} {a D : ℚ} (hx : Fits left x a)
    (pos : 0 < D)
    (native : ∀ A, Seen.value x = some A → Rounded (x/d) (A/D) underflowError) :
    Fits (left.quotient D) (x/d) (a/D) := by
  intro safe
  obtain ⟨A, hA, ma, ea⟩ := hx (round_safe safe)
  have bound {z M : ℚ} (h : |z| ≤ M) : |z/D| ≤ M/D := by
    rw [abs_div, abs_of_pos pos]
    exact div_le_div_of_nonneg_right h pos.le
  have pert : |A/D - a/D| ≤ left.error/D := by rw [← sub_div]; exact bound ea
  exact round_fits (bound ma) pert (native A hA) safe

private theorem fits_add {left right : Bound} {x y : Seen} {a b : ℚ} (hx : Fits left x a)
    (hy : Fits right y b)
    (native : ∀ A B, Seen.value x = some A → Seen.value y = some B → Rounded (x+y) (A+B) 0) :
    Fits (left.sum right) (x+y) (a+b) :=
  sum_fits (·+·) (·+·) hx hy (abs_add_bound a b _ _) (fun _ _ => add_perturbation) native

private theorem fits_sub {left right : Bound} {x y : Seen} {a b : ℚ} (hx : Fits left x a)
    (hy : Fits right y b)
    (native : ∀ A B, Seen.value x = some A → Seen.value y = some B → Rounded (x-y) (A-B) 0) :
    Fits (left.sum right) (x-y) (a-b) :=
  sum_fits (·-·) (·-·) hx hy (fun ma mb => (abs_sub a b).trans (add_le_add ma mb))
    (fun _ _ => sub_perturbation) native


private theorem decoded_of_finite {w : Float} (finite : w.isFinite = true) : ∃ q, E1.value w = some q :=
  Option.isSome_iff_exists.mp (by simpa only [E1.value_isSome] using finite)


private theorem add_native {x y : Seen} {a b : ℚ} (hx : x.value = some a) (hy : y.value = some b) :
    Rounded (x+y) (a+b) 0 := by
  intro small
  obtain ⟨fx, rawX⟩ := Seen.value_iff.mp hx
  obtain ⟨fy, rawY⟩ := Seen.value_iff.mp hy
  obtain ⟨q, hq⟩ := decoded_of_finite (CFDLeanFP.Binary64.add_isFinite rawX rawY small)
  exact ⟨q, (binary_value (·+·) fx fy).trans hq, by simpa only [add_zero, unitRoundoff, CFDLeanFP.Binary64.u] using CFDLeanFP.Binary64.add_error rawX rawY hq⟩

private theorem sub_native {x y : Seen} {a b : ℚ} (hx : x.value = some a) (hy : y.value = some b) :
    Rounded (x-y) (a-b) 0 := by
  intro small
  obtain ⟨fx, rawX⟩ := Seen.value_iff.mp hx
  obtain ⟨fy, rawY⟩ := Seen.value_iff.mp hy
  obtain ⟨q, hq⟩ := decoded_of_finite (CFDLeanFP.Binary64.sub_isFinite rawX rawY small)
  exact ⟨q, (binary_value (·-·) fx fy).trans hq, by simpa only [add_zero, unitRoundoff, CFDLeanFP.Binary64.u] using CFDLeanFP.Binary64.sub_error rawX rawY hq⟩

private theorem mul_native {x y : Seen} {a b : ℚ} (hx : x.value = some a) (hy : y.value = some b) :
    Rounded (x*y) (a*b) underflowError := by
  intro small
  obtain ⟨fx, rawX⟩ := Seen.value_iff.mp hx
  obtain ⟨fy, rawY⟩ := Seen.value_iff.mp hy
  obtain ⟨q, hq⟩ := decoded_of_finite (CFDLeanFP.Binary64.mul_isFinite rawX rawY (abs_mul a b ▸ small))
  exact ⟨q, (binary_value (·*·) fx fy).trans hq, CFDLeanFP.Binary64.mul_error rawX rawY hq⟩

private theorem div_native {x y : Seen} {a b : ℚ} (hx : x.value = some a) (hy : y.value = some b) (hb : 0 < b) :
    Rounded (x/y) (a/b) underflowError := by
  intro small
  obtain ⟨fx, rawX⟩ := Seen.value_iff.mp hx
  obtain ⟨fy, rawY⟩ := Seen.value_iff.mp hy
  obtain ⟨q, hq⟩ := decoded_of_finite (CFDLeanFP.Binary64.div_isFinite rawX rawY hb.ne' small)
  exact ⟨q, (binary_value (·/·) fx fy).trans hq, CFDLeanFP.Binary64.div_error rawX rawY hb.ne' hq⟩

private theorem neg_native {x : Seen} {a : ℚ} (h : x.value = some a) : (-x).value = some (-a) :=
  (unary_value (-·) (Seen.value_iff.mp h).1).trans (CFDLeanFP.Binary64.value_neg (Seen.value_iff.mp h).2)

private theorem speed_native {x y : Seen} {a b : ℚ} (hx : x.value = some a) (hy : y.value = some b) :
    (Scalar.max (Scalar.abs x) (Scalar.abs y)).value = some (max |a| |b|) := by
  have ab {z : Seen} {q : ℚ} (h : z.value = some q) : (Scalar.abs z).value = some |q| :=
    (unary_value Float.abs (Seen.value_iff.mp h).1).trans (CFDLeanFP.Binary64.value_abs (Seen.value_iff.mp h).2)
  obtain ⟨fx, rawX⟩ := Seen.value_iff.mp (ab hx)
  obtain ⟨fy, rawY⟩ := Seen.value_iff.mp (ab hy)
  exact (binary_value Scalar.max fx fy).trans (CFDLeanFP.Binary64.value_max rawX rawY)

private theorem two_value : (Scalar.two : Seen).value = some 2 :=
  (Seen.value_input _).trans CFDLeanFP.Binary64.value_two

private theorem face_fits {l r : Seen} {a b B : ℚ} (hl : Seen.value l = some a) (hr : Seen.value r = some b)
    (ma : |a| ≤ B) (mb : |b| ≤ B) :
    let cell := Bound.input B
    let flux := (cell.product cell).quotient 2
    Fits (((flux.sum flux).quotient 2).sum ((cell.quotient 2).product (cell.sum cell)))
      (Scalar.rusanov l r) (Scalar.rusanov a b) := by
  let cell := Bound.input B
  have bf {w : Seen} {z : ℚ} (hw : Seen.value w = some z) (hz : |z| ≤ B) :
      Fits ((cell.product cell).quotient 2) (Scalar.burgersFlux w) (Scalar.burgersFlux z) := by
    exact quotient_fits (product_fits (fits_input hw hz) (fits_input hw hz) (fun _ _ => mul_native))
      (by norm_num : (0 : ℚ) < 2) (fun _ H => div_native H two_value (by norm_num))
  have sp := fits_input (speed_native hl hr) (show abs (max |a| |b|) ≤ B by
    rw [abs_of_nonneg ((abs_nonneg a).trans (le_max_left _ _))]; exact max_le ma mb)
  exact fits_sub
    (quotient_fits (fits_add (bf hl ma) (bf hr mb) (fun _ _ => add_native)) (by norm_num : (0 : ℚ) < 2)
      (fun _ H => div_native H two_value (by norm_num)))
    (product_fits (quotient_fits sp (by norm_num : (0 : ℚ) < 2) (fun _ H => div_native H two_value (by norm_num)))
      (fits_sub (fits_input hr mb) (fits_input hl ma) (fun _ _ => sub_native)) (fun _ _ => mul_native))
    (fun _ _ => sub_native)

private theorem cell_fits {left mid right width dt : Seen} {l c r d t B T : ℚ}
    (lword : Seen.value left = some l) (cword : Seen.value mid = some c) (rword : Seen.value right = some r)
    (w : Seen.value width = some d) (time : Seen.value dt = some t)
    (ml : |l| ≤ B) (mc : |c| ≤ B) (mr : |r| ≤ B) (mt : |t| ≤ T) (positive : 0 < d) :
    Fits (forwardEuler B d T)
      (mid + dt * (-(Scalar.rusanov mid right - Scalar.rusanov left mid) / width))
      (c + t * (-(Scalar.rusanov c r - Scalar.rusanov l c) / d)) := by
  have a := face_fits cword rword mc mr
  have b := face_fits lword cword ml mc
  have diff := fits_sub a b (fun _ _ => sub_native)
  have negFits {est : Bound} {x : Seen} {v : ℚ} (h : Fits est x v) : Fits est (-x) (-v) := by
    intro hs
    obtain ⟨q, hq, m, e⟩ := h hs
    exact ⟨-q, neg_native hq, by simpa only [abs_neg] using m,
      by simpa only [neg_sub_neg, abs_sub_comm v q] using e⟩
  exact fits_add (fits_input cword mc) (product_fits (fits_input time mt)
    (quotient_fits (negFits diff) positive (fun _ H => div_native H w positive)) (fun _ _ => mul_native))
    (fun _ _ => add_native)

private theorem local_array {n : Nat} {initial : Fin n → Seen} {q : Fin n → ℚ}
    {width dt : Seen} {d t B T : ℚ} (decoded : ∀ i, Seen.value (initial i) = some (q i))
    (bounds : ∀ i, |q i| ≤ B) (w : Seen.value width = some d) (time : Seen.value dt = some t)
    (mt : |t| ≤ T) (positive : 0 < d) (safe : (forwardEuler B d T).peak ≤ maxFinite) :
    let next := uniformBurgersFirstOrder width dt (Array.ofFn initial)
    let target := uniformBurgersFirstOrder d t (Array.ofFn q)
    ∀ i : Fin n, ∃ word, Seen.value (next[i.val]'(by simp [next, uniformBurgersFirstOrder, i.isLt])) = some word ∧
      |word - target[i.val]'(by simp [target, uniformBurgersFirstOrder, i.isLt])| ≤ (forwardEuler B d T).error := by
  intro next target i
  let left : Fin n := ⟨(i.val + n - 1) % n, pred_mod_lt i⟩
  let right : Fin n := ⟨(i.val + 1) % n, succ_mod_lt i⟩
  obtain ⟨v, verified, _, err⟩ := cell_fits
    (decoded left) (decoded i) (decoded right) w time (bounds left) (bounds i) (bounds right) mt positive safe
  have hi : i.val < (Array.ofFn initial).size := by simp [i.isLt]
  have hq : i.val < (Array.ofFn q).size := by simp [i.isLt]
  have nextCell := FV1D.Compatibility.uniformBurgersFirstOrder_apply width dt (Array.ofFn initial)
    ⟨i.val, hi⟩
  have targetCell := FV1D.Compatibility.uniformBurgersFirstOrder_apply d t (Array.ofFn q)
    ⟨i.val, hq⟩
  change next[i.val]'(by simp [next, uniformBurgersFirstOrder]) = _ at nextCell
  change target[i.val]'(by simp [target, uniformBurgersFirstOrder]) = _ at targetCell
  rw [nextCell, targetCell]
  exact ⟨v,
    by simpa only [Fin.getElem_fin, nextIdx, prevIdx, Array.getElem_ofFn, Array.size_ofFn, left, right]
      using verified,
    by simpa only [Fin.getElem_fin, nextIdx, prevIdx, Array.getElem_ofFn, Array.size_ofFn, left, right]
      using err⟩

/-- The finite flag covers all operands of every update reaching the cell, under the same kernel. -/
private theorem tracked_local {n : Nat} {initial : Fin n → Float} {q : Fin n → ℚ}
    {width dt : Float} {d t B T : ℚ} (decoded : ∀ i, E1.value (initial i) = some (q i))
    (bounds : ∀ i, |q i| ≤ B) (w : E1.value width = some d) (time : E1.value dt = some t)
    (mt : |t| ≤ T) (positive : 0 < d) (safe : (forwardEuler B d T).peak ≤ maxFinite) :
    let next := uniformBurgersFirstOrder (Seen.input width) (Seen.input dt) (Array.ofFn fun i => Seen.input (initial i))
    let target := uniformBurgersFirstOrder d t (Array.ofFn q)
    ∀ i : Fin n, ∃ word, (next[i.val]'(by simp [next, uniformBurgersFirstOrder, i.isLt])).finite = true ∧
      E1.value (next[i.val]'(by simp [next, uniformBurgersFirstOrder, i.isLt])).word = some word ∧
      |word - target[i.val]'(by simp [target, uniformBurgersFirstOrder, i.isLt])| ≤ (forwardEuler B d T).error := by
  intro next target i
  obtain ⟨v, h, err⟩ := local_array (fun i => (Seen.value_input _).trans (decoded i))
    bounds ((Seen.value_input _).trans w) ((Seen.value_input _).trans time) mt positive safe i
  exact ⟨v, (Seen.value_iff.mp h).1, (Seen.value_iff.mp h).2, err⟩
/-- Each rounded cell update is finite and within the rational a priori defect of the exact update. -/
private theorem word_defect {n : Nat} {initial : Fin n → Float} {q : Fin n → ℚ}
    {width dt : Float} {d t B T : ℚ} (decoded : ∀ i, E1.value (initial i) = some (q i))
    (bounds : ∀ i, |q i| ≤ B) (w : E1.value width = some d) (time : E1.value dt = some t)
    (mt : |t| ≤ T) (positive : 0 < d) (safe : (forwardEuler B d T).peak ≤ maxFinite) :
    let next := uniformBurgersFirstOrder width dt (Array.ofFn initial)
    let target := uniformBurgersFirstOrder d t (Array.ofFn q)
    ∀ i : Fin n, ∃ word, E1.value (next[i.val]'(by simp [next, uniformBurgersFirstOrder, i.isLt])) = some word ∧
      |word - target[i.val]'(by simp [target, uniformBurgersFirstOrder, i.isLt])| ≤ (forwardEuler B d T).error := by
  intro next target i
  obtain ⟨q', _, h, err⟩ := tracked_local decoded bounds w time mt positive safe i
  have sizes := seen_shared_step width dt initial
  have atCell := congrArg (fun (v : Array Float) => v[i.val]?) sizes
  have lt1 : i.val < ((uniformBurgersFirstOrder (.input width) (.input dt) (Array.ofFn fun k => Seen.input (initial k))).map Seen.word).size := by simp [uniformBurgersFirstOrder,i.isLt]
  have lt2 : i.val < (uniformBurgersFirstOrder width dt (Array.ofFn initial)).size := by simp [uniformBurgersFirstOrder,i.isLt]
  simp only [Array.getElem?_eq_getElem lt1, Array.getElem?_eq_getElem lt2, Array.getElem_map, Option.some.injEq] at atCell
  exact ⟨q', atCell ▸ h, err⟩

/-- The rational comparison state is the real FE step of the decoded initial cells. -/
private theorem real_defect {n : Nat} {initial : Fin n → Float} {q : Fin n → ℚ}
    {width dt : Float} {d t B T : ℚ} (decoded : ∀ i, E1.value (initial i) = some (q i))
    (bounds : ∀ i, |q i| ≤ B) (w : E1.value width = some d) (time : E1.value dt = some t)
    (mt : |t| ≤ T) (positive : 0 < d) (safe : (forwardEuler B d T).peak ≤ maxFinite) :
    let next := uniformBurgersFirstOrder width dt (Array.ofFn initial)
    let target := uniformBurgersFirstOrder (d : ℝ) (t : ℝ) (Array.ofFn (fun i => (q i : ℝ)))
    ∀ i : Fin n, ∃ word, E1.value (next[i.val]'(by simp [next, uniformBurgersFirstOrder, i.isLt])) = some word ∧
      |(word : ℝ) - target[i.val]'(by simp [target, uniformBurgersFirstOrder, i.isLt])| ≤
        ((forwardEuler B d T).error : ℝ) := by
  intro next target i
  obtain ⟨word, native, err⟩ := word_defect decoded bounds w time mt positive safe i
  have bridge := cast_shared_step d t (Array.ofFn q)
  have heq : target = (uniformBurgersFirstOrder d t (Array.ofFn q)).map (fun r : ℚ => (r : ℝ)) := by
    simpa [target, Array.map_ofFn, Function.comp_def] using bridge.symm
  refine ⟨word, native, ?_⟩
  simp only [heq, Array.getElem_map]
  exact_mod_cast err

open CFDLean.Exec.E1.Interval CFDLean.Exec.FV.Contracts.Certification

private theorem observed_fe (dx dt : Float) (a : Array Float) :
    FV1DDriver.observedStep (M := Id) FV1D.TimeIntegrator.forwardEuler (fun _ _ => ())
      ((FV1DDriver.burgersPhysics .firstOrder (.uniform dx) a.size).fe dt)
      (FV1DDriver.burgersPhysics .firstOrder (.uniform dx) a.size).blend a =
        uniformBurgersFirstOrder dx dt a :=
  (firstOrder_native_dispatch .forwardEuler 0 dx 0 dt a).symm

/-- The arithmetic-independent indexed binding applies to the instrumented scalar as well. -/
private theorem indexed_fe {α : Type} [Scalar α] (dx dt : α) (u : Array α) :
    FV.Periodic1D.advanceIndexedArray .uniformBurgers (fun _ : Fin u.size => dx) 0 legacyBurgers
      (FV.scalarComponents α) FV.firstOrder (fun i => #[i]) Scalar.half 0 dt (fun i => u[i]'i.isLt) =
        uniformBurgersFirstOrder dx dt u := by
  unfold uniformBurgersFirstOrder
  rw [FV.Periodic1D.advanceIndexedArray_eq]

/-- The exact shared operator implements the mathematical Rusanov step. -/
theorem shared_fe_reference {n : Nat} [NeZero n] (dx dt : ℝ) (u : Fin n → ℝ) :
    uniformBurgersFirstOrder dx dt (Array.ofFn u) =
      Array.ofFn (CFDLean.Burgers.Rusanov.eulerStep (CFDLean.Exec.finGrid n) dx dt u) :=
  (represents_iff_eq_ofFn _ _).mp
    (uniformBurgersFirstOrder_refines _ _ (represents_ofFn _))

/-- Erasing the finite flags recovers the binary64 results of each public implementation. -/
theorem shared_local_words {n : Nat} (width dt : Float) (initial : Fin n → Float) :
    let old := Array.ofFn initial
    let tracked := Array.ofFn fun i => Seen.input (initial i)
    let indexed {α : Type} [Scalar α] (dx t : α) (a : Array α) :=
      FV.Periodic1D.advanceIndexedArray .uniformBurgers (fun _ : Fin a.size => dx) 0 legacyBurgers
        (FV.scalarComponents α) FV.firstOrder (fun i => #[i]) Scalar.half 0 t (fun i => a[i]'i.isLt)
    (uniformBurgersFirstOrder (Seen.input width) (Seen.input dt) tracked).map Seen.word = uniformBurgersFirstOrder width dt old ∧
      (indexed (Seen.input width) (Seen.input dt) tracked).map Seen.word = indexed width dt old := by
  intro old tracked indexed
  exact ⟨seen_shared_step width dt initial,
    (congrArg (Array.map Seen.word) (indexed_fe _ _ _)).trans
      ((seen_shared_step width dt initial).trans (indexed_fe width dt old).symm)⟩

/-- The arithmetic feeding each output is finite in both public implementations of the FE step. -/
theorem shared_local_finite {n : Nat} {initial : Fin n → Float} {q : Fin n → ℚ}
    {width dt : Float} {d t B T : ℚ} (decoded : ∀ i, E1.value (initial i) = some (q i))
    (bounds : ∀ i, |q i| ≤ B) (w : E1.value width = some d) (time : E1.value dt = some t)
    (mt : |t| ≤ T) (positive : 0 < d) (safe : (forwardEuler B d T).peak ≤ maxFinite) :
    let old := Array.ofFn fun i => Seen.input (initial i)
    let fe := uniformBurgersFirstOrder (Seen.input width) (Seen.input dt) old
    let indexed := FV.Periodic1D.advanceIndexedArray .uniformBurgers (fun _ : Fin old.size => Seen.input width)
      0 legacyBurgers (FV.scalarComponents Seen) FV.firstOrder (fun i => #[i]) Scalar.half 0 (Seen.input dt)
      (fun i => old[i]'i.isLt)
    ∀ i : Fin n, (fe[i.val]?.map Seen.finite) = some true ∧ (indexed[i.val]?.map Seen.finite) = some true := by
  intro old fe indexed i
  have eqn : indexed = fe := indexed_fe _ _ _
  obtain ⟨_, finite, _, _⟩ := tracked_local decoded bounds w time mt positive safe i
  have ix : i.val < fe.size := by simp [fe, old, uniformBurgersFirstOrder, i.isLt]
  rw [eqn, Array.getElem?_eq_getElem ix, Option.map_some]
  exact ⟨congrArg some finite, congrArg some finite⟩

/-- Each observed output decodes to a value within the computed local defect of the exact shared step. -/
theorem shared_local_defect {n : Nat} {initial : Fin n → Float} {q : Fin n → ℚ}
    {width dt : Float} {d t B T : ℚ} (decoded : ∀ i, E1.value (initial i) = some (q i))
    (bounds : ∀ i, |q i| ≤ B) (w : E1.value width = some d) (time : E1.value dt = some t)
    (mt : |t| ≤ T) (positive : 0 < d) (safe : (forwardEuler B d T).peak ≤ maxFinite) :
    let old := Array.ofFn initial
    let physics := FV1DDriver.burgersPhysics .firstOrder (.uniform width) old.size
    let observed : Array Float := FV1DDriver.observedStep (M := Id) FV1D.TimeIntegrator.forwardEuler (fun _ _ => ())
      (physics.fe dt) physics.blend old
    let exactState := uniformBurgersFirstOrder (d : ℝ) (t : ℝ) (Array.ofFn fun i => (q i : ℝ))
    ∀ i : Fin n, ∃ word : ℚ, ∃ ideal : ℝ, observed[i.val]?.bind E1.value = some word ∧
      exactState[i.val]? = some ideal ∧ |(word : ℝ) - ideal| ≤ ((forwardEuler B d T).error : ℝ) := by
  intro old physics observed exactState i
  obtain ⟨v, h, err⟩ := real_defect decoded bounds w time mt positive safe i
  have dispatch : observed = uniformBurgersFirstOrder width dt old := observed_fe width dt old
  rw [dispatch, Array.getElem?_eq_getElem (by simp [old, i.isLt]),
    Array.getElem?_eq_getElem (by simp [exactState, i.isLt])]
  exact ⟨v, _, h, rfl, err⟩

/-- Compatibility statement for the archived FP2 local word comparison. -/
theorem local_words {n : Nat} (width dt : Float) (initial : Fin n → Float) :
    let old := Array.ofFn initial
    let tracked := Array.ofFn fun i => Seen.input (initial i)
    let indexed {α : Type} [Scalar α] (dx t : α) (a : Array α) :=
      FV.Periodic1D.advanceIndexedArray .uniformBurgers (fun _ : Fin a.size => dx) 0 legacyBurgers
        (FV.scalarComponents α) FV.firstOrder (fun i => #[i]) Scalar.half 0 t (fun i => a[i])
    (eulerStepArray (Seen.input width) (Seen.input dt) tracked).map Seen.word = eulerStepArray width dt old ∧
      (indexed (Seen.input width) (Seen.input dt) tracked).map Seen.word = indexed width dt old := by
  exact shared_local_words width dt initial

/-- Compatibility statement for the archived FP2 finite-flag comparison. -/
theorem local_finite {n : Nat} {initial : Fin n → Float} {q : Fin n → ℚ}
    {width dt : Float} {d t B T : ℚ} (decoded : ∀ i, E1.value (initial i) = some (q i))
    (bounds : ∀ i, |q i| ≤ B) (w : E1.value width = some d) (time : E1.value dt = some t)
    (mt : |t| ≤ T) (positive : 0 < d) (safe : (forwardEuler B d T).peak ≤ maxFinite) :
    let old := Array.ofFn fun i => Seen.input (initial i)
    let fe := eulerStepArray (Seen.input width) (Seen.input dt) old
    let indexed := FV.Periodic1D.advanceIndexedArray .uniformBurgers (fun _ : Fin old.size => Seen.input width)
      0 legacyBurgers (FV.scalarComponents Seen) FV.firstOrder (fun i => #[i]) Scalar.half 0 (Seen.input dt)
      (fun i => old[i])
    ∀ i : Fin n, (fe[i.val]?.map Seen.finite) = some true ∧ (indexed[i.val]?.map Seen.finite) = some true := by
  exact shared_local_finite decoded bounds w time mt positive safe

/-- Compatibility statement for the archived FP2 exact reference. -/
theorem local_defect {n : Nat} {initial : Fin n → Float} {q : Fin n → ℚ}
    {width dt : Float} {d t B T : ℚ} (decoded : ∀ i, E1.value (initial i) = some (q i))
    (bounds : ∀ i, |q i| ≤ B) (w : E1.value width = some d) (time : E1.value dt = some t)
    (mt : |t| ≤ T) (positive : 0 < d) (safe : (forwardEuler B d T).peak ≤ maxFinite) :
    let old := Array.ofFn initial
    let physics := FV1DDriver.burgersPhysics .firstOrder (.uniform width) old.size
    let observed : Array Float := FV1DDriver.observedStep (M := Id) FV1D.TimeIntegrator.forwardEuler (fun _ _ => ())
      (physics.fe dt) physics.blend old
    let exactState := FV1D.burgersStep .firstOrder .forwardEuler (.uniform (d : ℝ)) (t : ℝ)
      (Array.ofFn fun i => (q i : ℝ))
    ∀ i : Fin n, ∃ word : ℚ, ∃ ideal : ℝ, observed[i.val]?.bind E1.value = some word ∧
      exactState[i.val]? = some ideal ∧ |(word : ℝ) - ideal| ≤ ((forwardEuler B d T).error : ℝ) := by
  intro old physics observed exactState i
  have reference : exactState = uniformBurgersFirstOrder (d : ℝ) (t : ℝ)
      (Array.ofFn fun i => (q i : ℝ)) :=
    (firstOrder_real_dispatch .forwardEuler d t _).symm
  rw [reference]
  exact shared_local_defect decoded bounds w time mt positive safe i


/-- A priori rounding bound for two binary64 products followed by their sum. -/
def blendBound (amplitude a b : ℚ) : Bound :=
  ((Bound.input |a|).product (Bound.input amplitude)).sum
    ((Bound.input |b|).product (Bound.input amplitude))

theorem blend_cell_finite {aWord bWord xWord yWord : Float} {a b x y amplitude : ℚ}
    (decodeA : E1.value aWord = some a) (decodeB : E1.value bWord = some b)
    (decodeX : E1.value xWord = some x) (decodeY : E1.value yWord = some y)
    (boundX : |x| ≤ amplitude) (boundY : |y| ≤ amplitude)
    (safe : (blendBound amplitude a b).peak ≤ maxFinite) :
    (aWord*xWord).isFinite = true ∧ (bWord*yWord).isFinite = true ∧
      ∃ output, E1.value ((aWord*xWord) + (bWord*yWord)) = some output ∧
        |output - (a*x + b*y)| ≤ (blendBound amplitude a b).error := by
  let leftBound := (Bound.input |a|).product (Bound.input amplitude)
  let rightBound := (Bound.input |b|).product (Bound.input amplitude)
  have left : Fits leftBound (Seen.input aWord * Seen.input xWord) (a*x) :=
    product_fits (fits_input ((Seen.value_input aWord).trans decodeA) (le_refl _))
      (fits_input ((Seen.value_input xWord).trans decodeX) boundX) (fun _ _ => mul_native)
  have right : Fits rightBound (Seen.input bWord * Seen.input yWord) (b*y) :=
    product_fits (fits_input ((Seen.value_input bWord).trans decodeB) (le_refl _))
      (fits_input ((Seen.value_input yWord).trans decodeY) boundY) (fun _ _ => mul_native)
  have inherited : max leftBound.peak rightBound.peak ≤ maxFinite := round_safe safe
  obtain ⟨l, hl, _, _⟩ := left ((le_max_left _ _).trans inherited)
  obtain ⟨r, hr, _, _⟩ := right ((le_max_right _ _).trans inherited)
  obtain ⟨output, decoded, _, error⟩ := fits_add left right (fun _ _ => add_native) safe
  have lFinite := (Seen.value_iff.mp hl).2
  have rFinite := (Seen.value_iff.mp hr).2
  change E1.value (aWord*xWord) = some l at lFinite
  change E1.value (bWord*yWord) = some r at rFinite
  exact ⟨by rw [← E1.value_isSome, lFinite]; rfl,
    by rw [← E1.value_isSome, rFinite]; rfl, output, (Seen.value_iff.mp decoded).2, error⟩

end CFDLeanFP.BurgersFE
