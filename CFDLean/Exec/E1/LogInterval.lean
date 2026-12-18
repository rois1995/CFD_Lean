import CFDLean.Exec.E1.DyadicRelation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.GCongr

/-! Outward bounds for the logarithm with binary range reduction and a bounded series. -/

namespace CFDLean.Exec.E1.Interval

open scoped BigOperators

private def exactValue (p : Nat) (q : ℚ) : Eval p := ⟨round p q q⟩

private theorem exactValue_fits (p : Nat) (q : ℚ) : (exactValue p q).Fits (q : ℝ) :=
  Eval.fitsConstant p q

private def coefficients (p : Nat) : Array Result :=
  Array.ofFn fun i : Fin 128 => (exactValue p (1 / (2 * i.val + 1 : ℕ))).result

private def coefficients160 : Array Result := coefficients 160
private def coefficients320 : Array Result := coefficients 320

private def logCoefficient (p i : Nat) : Eval p :=
  let default := fun () => exactValue p (1 / (2 * i + 1 : ℕ))
  let table := if p = 160 then coefficients160 else if p = 320 then coefficients320 else #[]
  match table[i]? with
  | some rounded => ⟨rounded⟩
  | none => default ()

private theorem logCoefficient_eq (p i : Nat) :
    logCoefficient p i = exactValue p (1 / (2 * i + 1 : ℕ)) := by
  unfold logCoefficient
  split
  · subst p
    by_cases hi : i < 128 <;> simp [coefficients160, coefficients, exactValue, hi]
  · split
    · subst p
      by_cases hi : i < 128 <;> simp [coefficients320, coefficients, exactValue, hi]
    · rfl

private noncomputable def grid (p : Nat) (x : ℤ) : ℝ := (x : ℝ) / (2 : ℝ) ^ p

private theorem grid_lower (p : Nat) (x y c : ℤ) :
    grid p (c + ((x * y) >>> p)) ≤ grid p c + grid p x * grid p y := by
  let scale : ℝ := (2 : ℝ)^p
  have positive : 0 < scale := by dsimp [scale]; positivity
  have nonzero : (2 : ℤ)^p ≠ 0 := by positivity
  have division := Int.ediv_mul_le (x * y) nonzero
  have shifted : (((x * y) >>> p : ℤ) : ℝ) * scale ≤ (x : ℝ) * (y : ℝ) := by
    rw [Int.shiftRight_eq_div_pow]
    have casted := (Int.cast_le (R := ℝ)).mpr division
    push_cast at casted
    simpa [scale] using casted
  have bound : grid p (((x * y) >>> p)) ≤ grid p x * grid p y := by
    change (((x * y) >>> p : ℤ) : ℝ) / scale ≤ (x : ℝ) / scale * ((y : ℝ) / scale)
    rw [div_mul_div_comm, div_le_div_iff₀ positive (mul_pos positive positive)]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right shifted positive.le
  have addGrid : grid p (c + ((x * y) >>> p)) = grid p c + grid p ((x * y) >>> p) := by
    simp [grid, add_div]
  rw [addGrid]
  exact add_le_add_right bound _

private theorem grid_upper (p : Nat) (x y c : ℤ) :
    grid p c + grid p x * grid p y ≤ grid p (c - ((-(x * y)) >>> p)) := by
  have lower := grid_lower p (-x) y (-c)
  rw [neg_mul] at lower
  dsimp [grid] at lower ⊢
  push_cast at lower ⊢
  rw [add_div] at lower
  simp only [neg_div, neg_mul] at lower
  rw [sub_div]
  linarith

private theorem grid_bound_eq {x : Dyadic} {p : Nat} (h : x.precision = p) :
    (x.lo : ℝ) = grid p x.lower ∧ (x.hi : ℝ) = grid p x.upper := by
  constructor
  · have eq : x.lo = (x.lower : ℚ) / 2^x.precision := rfl
    simp [eq, grid, h]
  · have eq : x.hi = (x.upper : ℚ) / 2^x.precision := rfl
    simp [eq, grid, h]

private def hornerCombine {p : Nat} (c z r : Eval p) : Eval p :=
  ⟨match c.result, z.result, r.result with
   | .ok a, .ok b, .ok d =>
     if a.precision = p ∧ b.precision = p ∧ d.precision = p ∧ 0 ≤ b.lower ∧ 0 ≤ d.lower then
       let l := a.lower + ((b.lower * d.lower) >>> p)
       let h := a.upper - ((-(b.upper * d.upper)) >>> p)
       let cap : ℤ := (1 : ℤ) <<< (1024 + p)
       if |l| ≤ cap ∧ |h| ≤ cap then
         if order : l ≤ h then .ok ⟨p, l, h, order⟩ else .error .shape
       else .error .endpointLimit
     else (c + z * r).result
   | .error e, _, _ | _, .error e, _ | _, _, .error e => .error e⟩

private theorem hornerCombine_fits {p : Nat} {c z r : Eval p} {a b d : ℝ}
    (hc : c.Fits a) (hz : z.Fits b) (hr : r.Fits d) :
    (hornerCombine c z r).Fits (a + b * d) := by
  rcases c with ⟨error | c⟩
  · trivial
  rcases z with ⟨error | z⟩
  · trivial
  rcases r with ⟨error | r⟩
  · trivial
  have fallback := Eval.fitsAdd hc (Eval.fitsMul hz hr)
  change c.Contains a at hc
  change z.Contains b at hz
  change r.Contains d at hr
  by_cases gate : c.precision = p ∧ z.precision = p ∧ r.precision = p ∧ 0 ≤ z.lower ∧ 0 ≤ r.lower
  · simp only [Eval.Fits, hornerCombine]
    rw [ite_eq_left gate]
    obtain ⟨cp, zp, rp, zpos, rpos⟩ := gate
    have cb := grid_bound_eq cp
    have zb := grid_bound_eq zp
    have rb := grid_bound_eq rp
    rw [Dyadic.Contains, cb.1, cb.2] at hc
    rw [Dyadic.Contains, zb.1, zb.2] at hz
    rw [Dyadic.Contains, rb.1, rb.2] at hr
    have zNonneg : 0 ≤ grid p z.lower := div_nonneg (by exact_mod_cast zpos) (by positivity)
    have rNonneg : 0 ≤ grid p r.lower := div_nonneg (by exact_mod_cast rpos) (by positivity)
    split
    · split
      · simp only [Encloses, Dyadic.Contains]
        rw [(grid_bound_eq rfl).1, (grid_bound_eq rfl).2]
        refine ⟨(grid_lower p z.lower r.lower c.lower).trans ?_, ?_⟩
        · exact add_le_add hc.1 (mul_le_mul hz.1 hr.1 rNonneg (zNonneg.trans hz.1))
        · exact (add_le_add hc.2 (mul_le_mul hz.2 hr.2 (rNonneg.trans hr.1) (zNonneg.trans (hz.1.trans hz.2)))).trans
            (grid_upper p z.upper r.upper c.upper)
      · trivial
    · trivial
  · simpa [Eval.Fits, hornerCombine, gate] using fallback

private def logPolynomial {p : Nat} (zSquared : Eval p) (index : Nat) : Nat → Eval p
  | 0 => exactValue p 0
  | n + 1 => hornerCombine (logCoefficient p index) zSquared (logPolynomial zSquared (index + 1) n)

private theorem logPolynomial_fits {p : Nat} {zz : Eval p} {z : ℝ} (hz : zz.Fits z)
    (index n : Nat) : (logPolynomial zz index n).Fits
      (∑ i ∈ Finset.range n, z ^ i / (2 * (index + i) + 1 : ℕ)) := by
  induction n generalizing index with
  | zero => simpa [logPolynomial] using exactValue_fits p 0
  | succ n ih =>
    rw [logPolynomial, logCoefficient_eq, Finset.sum_range_succ']
    have coefficient : (exactValue p (1 / (2 * index + 1 : ℕ))).Fits
        (1 / (2 * index + 1 : ℕ)) := by
      simpa using exactValue_fits p (1 / (2 * index + 1 : ℕ))
    have fit := hornerCombine_fits coefficient hz (ih (index + 1))
    convert fit using 1
    rw [Finset.mul_sum, add_comm]
    simp only [pow_zero, add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_div_assoc, pow_succ', show index + (j + 1) = index + 1 + j by omega]

private def logTail (n : Nat) (limit : ℚ) : ℚ :=
  2 * limit ^ (2 * n + 1) / (1 - limit ^ (2 : Nat))

theorem anchoredCorrectionTail160 : logTail 12 (1/256) < (1/2^160 : ℚ) := by
  norm_num [logTail]

theorem anchoredCorrectionTail320 : logTail 23 (1/256) < (1/2^320 : ℚ) := by
  have splitPower : (2 : ℚ)^320 = ((2 : ℚ)^160)^2 := by rw [← pow_mul]
  rw [splitPower]
  norm_num [logTail]

private def logReducedBound (p n : Nat) (q limit : ℚ) : Result :=
  let z := (q - 1) / (q + 1)
  if q < 1 ∨ limit < z ∨ 1 ≤ limit then .error .invalidParameters else do
    let approximate := exactValue p (2 * z) * logPolynomial (exactValue p (z ^ (2 : Nat))) 0 n
    let i ← approximate.result
    round p i.lo (i.hi + logTail n limit)

private theorem logReducedBound_encloses (p n : Nat) (q limit : ℚ) :
    Encloses (logReducedBound p n q limit) (Real.log q) := by
  let z : ℚ := (q - 1) / (q + 1)
  unfold logReducedBound
  change Encloses (if q < 1 ∨ limit < z ∨ 1 ≤ limit then _ else _) _
  by_cases range : q < 1 ∨ limit < z ∨ 1 ≤ limit
  · simp [range, Encloses]
  simp only [range, ↓reduceIte]
  push Not at range
  let t : ℝ := z
  have qOne : (1 : ℝ) ≤ q := by exact_mod_cast range.1
  have ht : t = ((q : ℝ) - 1) / ((q : ℝ) + 1) := by simp [t, z]
  have tNonnegative : 0 ≤ t := by rw [ht]; positivity
  have tBound : t ≤ limit := Rat.cast_le.mpr range.2.1
  have limitSmall : (limit : ℝ) < 1 := by exact_mod_cast range.2.2
  have tSmall : t < 1 := tBound.trans_lt limitSmall
  have ratio : (1 + t) / (1 - t) = q := by
    rw [ht]
    field_simp [show (q : ℝ) + 1 ≠ 0 by positivity]
    ring
  have seriesEq :
      2 * t * (∑ i ∈ Finset.range n, (t ^ 2) ^ i / (2 * (0 + i) + 1 : ℕ)) =
        2 * (∑ i ∈ Finset.range n, t ^ (2 * i + 1) / (2 * i + 1 : ℕ)) := by
    simp only [zero_add, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← pow_mul, pow_succ]
    ring
  have cFit : (exactValue p (2 * z)).Fits (2 * t) := by
    simpa [t] using exactValue_fits p (2 * z)
  have zzFit : (exactValue p (z ^ (2 : Nat))).Fits (t ^ 2) := by
    simpa [t] using exactValue_fits p (z ^ (2 : Nat))
  have fit := Eval.fitsMul cFit (logPolynomial_fits zzFit 0 n)
  rw [seriesEq] at fit
  have lower := Real.sum_range_le_log_div tNonnegative tSmall n
  have upper := Real.log_div_le_sum_range_add tNonnegative tSmall n
  rw [ratio] at lower upper
  have tail : 2 * t ^ (2 * n + 1) / (1 - t ^ 2) ≤ (logTail n limit : ℝ) := by
    simp only [logTail, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one]
    have limitNonnegative := tNonnegative.trans tBound
    have dpos : 0 < 1 - (limit : ℝ)^2 := by
      have prod := mul_pos (sub_pos.mpr limitSmall) (by linarith : 0 < (limit : ℝ) + 1)
      nlinarith only [prod]
    have greater : 1 - (limit : ℝ)^2 ≤ 1 - t^2 :=
      sub_le_sub_left (pow_le_pow_left₀ tNonnegative tBound _) _
    have numerator : 2 * t ^ (2*n+1) ≤ 2 * (limit : ℝ) ^ (2*n+1) := by
      gcongr
    exact (div_le_div_of_nonneg_right numerator (dpos.le.trans greater)).trans
      (div_le_div_of_nonneg_left (by positivity) dpos greater)
  change Encloses ((exactValue p (2 * z) * logPolynomial (exactValue p (z ^ (2 : Nat))) 0 n).result.bind
    (fun i => round p i.lo (i.hi + logTail n limit))) (Real.log q)
  cases h : (exactValue p (2 * z) * logPolynomial (exactValue p (z ^ (2 : Nat))) 0 n).result with
  | error e => trivial
  | ok i =>
    have enclosed : i.Contains (2 * ∑ j ∈ Finset.range n, t ^ (2 * j + 1) / (2 * j + 1 : ℕ)) := by
      simpa [Eval.Fits, h, Encloses] using fit
    push_cast at enclosed
    rw [mul_div_assoc] at tail
    change Encloses (round p i.lo (i.hi + logTail n limit)) (Real.log q)
    refine round_encloses p (enclosed.1.trans (by linarith)) ?_
    push_cast
    have bound := enclosed.2
    linarith only [bound, upper, tail]

private def logReduced (p n : Nat) (q : ℚ) : Result := logReducedBound p n q (1/3)

private theorem logReduced_encloses (p n : Nat) (q : ℚ) :
    Encloses (logReduced p n q) (Real.log q) := logReducedBound_encloses p n q (1/3)

private def anchor (i : Nat) : ℚ := 1 + (i : ℚ) / 128

private def anchorTable (p n : Nat) : Array Result :=
  Array.ofFn fun i : Fin 129 => logReduced p n (anchor i.val)

private def anchor160 : Array Result := anchorTable 160 64
private def anchor320 : Array Result := anchorTable 320 128

private def anchorLog (p n i : Nat) : Result :=
  let table := if p = 160 ∧ n = 64 then anchor160
    else if p = 320 ∧ n = 128 then anchor320 else #[]
  match table[i]? with
  | some box => box
  | none => logReduced p n (anchor i)

private theorem anchorLog_encloses (p n i : Nat) :
    Encloses (anchorLog p n i) (Real.log (anchor i)) := by
  suffices same : anchorLog p n i = logReduced p n (anchor i) by
    exact same ▸ logReduced_encloses p n (anchor i)
  unfold anchorLog
  split
  · rcases ‹p = 160 ∧ n = 64› with ⟨rfl, rfl⟩
    by_cases small : i < 129 <;> simp [anchor160, anchorTable, small]
  · split
    · rcases ‹p = 320 ∧ n = 128› with ⟨rfl, rfl⟩
      by_cases small : i < 129 <;> simp [anchor320, anchorTable, small]
    · rfl

/-- The anchor uses the full series. Enclose the correction with a grouped tail bounded
by the geometric series on the much smaller correction interval. -/
private def logReducedAnchored (p n : Nat) (q : ℚ) : Eval p :=
  if p = 160 ∧ n = 64 ∨ p = 320 ∧ n = 128 then
    let index := (((q - 1) * 128).floor).toNat
    let correction := logReducedBound p (if p = 160 then 12 else 23) (q / anchor index) (1/256)
    (⟨anchorLog p n index⟩ : Eval p) + ⟨correction⟩
  else ⟨logReduced p n q⟩

private theorem logReducedAnchored_fits (p n : Nat) {q : ℚ} (hq : 0 < q) :
    (logReducedAnchored p n q).Fits (Real.log q) := by
  unfold logReducedAnchored
  split
  · let i := (((q - 1) * 128).floor).toNat
    have qa : (0 : ℝ) < q := by exact_mod_cast hq
    have ai : (0 : ℝ) < anchor i := by
      unfold anchor
      push_cast
      positivity
    have anchored := Eval.fitsAdd (p := p) (anchorLog_encloses p n i)
      (logReducedBound_encloses p (if p = 160 then 12 else 23) (q / anchor i) (1/256))
    have identity : Real.log (anchor i) + Real.log ((q / anchor i : ℚ) : ℝ) = Real.log q := by
      rw [Rat.cast_div, Real.log_div qa.ne' ai.ne']
      ring
    rw [← identity]
    exact anchored
  · exact logReduced_encloses p n q

private def logScale (q : ℚ) : ℤ :=
  let guess := (q.num.natAbs.log2 : ℤ) - q.den.log2
  if q < (2 : ℚ) ^ guess then guess - 1 else guess

private def logPoint (p n : Nat) (logTwo : Eval p) (q : ℚ) : Eval p :=
  let k := logScale q
  logReducedAnchored p n (q / (2 : ℚ) ^ k) + exactValue p k * logTwo

private theorem logPoint_fits (p n : Nat) {logTwo : Eval p} (hTwo : logTwo.Fits (Real.log 2))
    {q : ℚ} (hq : 0 < q) : (logPoint p n logTwo q).Fits (Real.log q) := by
  let k := logScale q
  have core : (logReducedAnchored p n (q / (2 : ℚ) ^ k)).Fits
      (Real.log ((q : ℝ) / (2 : ℝ) ^ k)) := by
    simpa using logReducedAnchored_fits p n (div_pos hq (by positivity : 0 < (2 : ℚ) ^ k))
  have expFit : (exactValue p k).Fits (k : ℝ) := by simpa using exactValue_fits p (k : ℚ)
  have fit := Eval.fitsAdd core (Eval.fitsMul expFit hTwo)
  have nonzero : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Real.log_div nonzero (by positivity), Real.log_zpow, sub_add_cancel] at fit
  exact fit

private def logTwo160 : Result := logReduced 160 64 2
private def logTwo320 : Result := logReduced 320 128 2

private def cachedLogTwo (p n : Nat) : Result :=
  if p = 160 ∧ n = 64 then logTwo160
  else if p = 320 ∧ n = 128 then logTwo320
  else logReduced p n 2

private theorem cachedLogTwo_eq (p n : Nat) : cachedLogTwo p n = logReduced p n 2 := by
  unfold cachedLogTwo
  split
  · rename_i h
    rcases h with ⟨rfl, rfl⟩
    rfl
  · split
    · rename_i h
      rcases h with ⟨rfl, rfl⟩
      rfl
    · rfl

/-- Enclose the lower endpoint by the full series. Concavity bounds the upper endpoint's increase. -/
def logInterval (p n : Nat) (x : Dyadic) : Result :=
  if x.lo ≤ 0 then .error .undecidedSign else do
    let logTwo : Eval p := ⟨cachedLogTwo p n⟩
    let lo ← (logPoint p n logTwo x.lo).result
    round p lo.lo (lo.hi + (x.hi - x.lo) / x.lo)

theorem logInterval_sound (p n : Nat) {x : Dyadic} {q : ℝ} (hq : x.Contains q) :
    Encloses (logInterval p n x) (Real.log q) := by
  unfold logInterval
  by_cases nonpositive : x.lo ≤ 0
  · simp [nonpositive, Encloses]
  have loPositive := lt_of_not_ge nonpositive
  have loReal : (0 : ℝ) < x.lo := by exact_mod_cast loPositive
  have qPositive := loReal.trans_le hq.1
  simp only [nonpositive, ↓reduceIte]
  let logTwo : Eval p := ⟨cachedLogTwo p n⟩
  have twoFit : logTwo.Fits (Real.log 2) := by
    simpa [logTwo, cachedLogTwo_eq, Eval.Fits] using logReduced_encloses p n 2
  have loFit := logPoint_fits p n twoFit loPositive
  change Encloses ((logPoint p n logTwo x.lo).result.bind fun lo =>
    round p lo.lo (lo.hi + (x.hi - x.lo) / x.lo)) (Real.log q)
  cases l : (logPoint p n logTwo x.lo).result with
  | error e => trivial
  | ok lo =>
    have boundsLo : lo.Contains (Real.log x.lo) := by
      simpa [Eval.Fits, l, Encloses] using loFit
    refine round_encloses p (boundsLo.1.trans (Real.log_le_log loReal hq.1)) ?_
    have growth := Real.log_le_sub_one_of_pos (div_pos qPositive loReal)
    rw [Real.log_div qPositive.ne' loReal.ne'] at growth
    have slope : q / (x.lo : ℝ) ≤ (x.hi : ℝ) / (x.lo : ℝ) :=
      div_le_div_of_nonneg_right hq.2 loReal.le
    push_cast
    rw [sub_div, div_self loReal.ne']
    linarith only [growth, boundsLo.2, slope]

def evalLog {p : Nat} (n : Nat) (x : Eval p) : Eval p := ⟨x.result.bind (logInterval p n)⟩

theorem evalLog_fits {p n : Nat} {x : Eval p} {q : ℝ} (hq : x.Fits q) :
    (evalLog n x).Fits (Real.log q) := by
  rcases x with ⟨error | enclosure⟩
  · trivial
  · exact logInterval_sound p n hq

end CFDLean.Exec.E1.Interval
