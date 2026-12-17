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

private def logPolynomial {p : Nat} (zSquared : Eval p) (index : Nat) : Nat → Eval p
  | 0 => exactValue p 0
  | n + 1 => logCoefficient p index +
      zSquared * logPolynomial zSquared (index + 1) n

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
    have fit := Eval.fitsAdd coefficient (Eval.fitsMul hz (ih (index + 1)))
    convert fit using 1
    rw [Finset.mul_sum, add_comm]
    simp only [pow_zero, add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_div_assoc, pow_succ', show index + (j + 1) = index + 1 + j by omega]

private def logTail (n : Nat) : ℚ :=
  2 * (1 / 3) ^ (2 * n + 1) / (1 - (1 / 3) ^ (2 : Nat))

private def logReduced (p n : Nat) (q : ℚ) : Result :=
  if q < 1 ∨ 2 < q then .error .invalidParameters else do
    let z := (q - 1) / (q + 1)
    let approximate := exactValue p (2 * z) * logPolynomial (exactValue p (z ^ (2 : Nat))) 0 n
    let i ← approximate.result
    round p i.lo (i.hi + logTail n)

private theorem logReduced_encloses (p n : Nat) (q : ℚ) :
    Encloses (logReduced p n q) (Real.log q) := by
  unfold logReduced
  by_cases range : q < 1 ∨ 2 < q
  · simp [range, Encloses]
  simp only [range, ↓reduceIte]
  push Not at range
  let z : ℚ := (q - 1) / (q + 1)
  let t : ℝ := z
  have qOne : (1 : ℝ) ≤ q := by exact_mod_cast range.1
  have qTwo : (q : ℝ) ≤ 2 := by exact_mod_cast range.2
  have ht : t = ((q : ℝ) - 1) / ((q : ℝ) + 1) := by simp [t, z]
  have tNonnegative : 0 ≤ t := by rw [ht]; positivity
  have tBound : t ≤ 1 / 3 := by
    rw [ht, div_le_iff₀ (by positivity)]
    linarith
  have tSmall : t < 1 := tBound.trans_lt (by norm_num)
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
  have tail : 2 * t ^ (2 * n + 1) / (1 - t ^ 2) ≤ (logTail n : ℝ) := by
    simp only [logTail, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat]
    gcongr <;> first | exact tBound | norm_num
  change Encloses ((exactValue p (2 * z) * logPolynomial (exactValue p (z ^ (2 : Nat))) 0 n).result.bind
    (fun i => round p i.lo (i.hi + logTail n))) (Real.log q)
  cases h : (exactValue p (2 * z) * logPolynomial (exactValue p (z ^ (2 : Nat))) 0 n).result with
  | error e => trivial
  | ok i =>
    have enclosed : i.Contains (2 * ∑ j ∈ Finset.range n, t ^ (2 * j + 1) / (2 * j + 1 : ℕ)) := by
      simpa [Eval.Fits, h, Encloses] using fit
    push_cast at enclosed
    rw [mul_div_assoc] at tail
    change Encloses (round p i.lo (i.hi + logTail n)) (Real.log q)
    refine round_encloses p (enclosed.1.trans (by linarith)) ?_
    push_cast
    have bound := enclosed.2
    linarith only [bound, upper, tail]

private def logScale (q : ℚ) : ℤ :=
  let guess := (q.num.natAbs.log2 : ℤ) - q.den.log2
  if q < (2 : ℚ) ^ guess then guess - 1 else guess

private def logPoint (p n : Nat) (logTwo : Eval p) (q : ℚ) : Eval p :=
  let k := logScale q
  (⟨logReduced p n (q / (2 : ℚ) ^ k)⟩ : Eval p) + exactValue p k * logTwo

private theorem logPoint_fits (p n : Nat) {logTwo : Eval p} (hTwo : logTwo.Fits (Real.log 2))
    {q : ℚ} (hq : 0 < q) : (logPoint p n logTwo q).Fits (Real.log q) := by
  let k := logScale q
  have core : (⟨logReduced p n (q / (2 : ℚ) ^ k)⟩ : Eval p).Fits
      (Real.log ((q : ℝ) / (2 : ℝ) ^ k)) := by
    simpa [Eval.Fits] using logReduced_encloses p n (q / (2 : ℚ) ^ k)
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

def logInterval (p n : Nat) (x : Dyadic) : Result :=
  if x.lo ≤ 0 then .error .undecidedSign else do
    let logTwo : Eval p := ⟨cachedLogTwo p n⟩
    let lo ← (logPoint p n logTwo x.lo).result
    if x.lo = x.hi then return lo
    let hi ← (logPoint p n logTwo x.hi).result
    round p lo.lo hi.hi

theorem logInterval_sound (p n : Nat) {x : Dyadic} {q : ℝ} (hq : x.Contains q) :
    Encloses (logInterval p n x) (Real.log q) := by
  unfold logInterval
  by_cases nonpositive : x.lo ≤ 0
  · simp [nonpositive, Encloses]
  have loPositive := lt_of_not_ge nonpositive
  have hiPositive := loPositive.trans_le x.lo_le_hi
  have loReal : (0 : ℝ) < x.lo := by exact_mod_cast loPositive
  have qPositive := loReal.trans_le hq.1
  simp only [nonpositive, ↓reduceIte]
  let logTwo : Eval p := ⟨cachedLogTwo p n⟩
  have twoFit : logTwo.Fits (Real.log 2) := by simpa [logTwo, cachedLogTwo_eq, Eval.Fits] using logReduced_encloses p n 2
  have loFit := logPoint_fits p n twoFit loPositive
  have hiFit := logPoint_fits p n twoFit hiPositive
  change Encloses ((logPoint p n logTwo x.lo).result.bind fun lo =>
    if x.lo = x.hi then .ok lo else
      (logPoint p n logTwo x.hi).result.bind fun hi => round p lo.lo hi.hi) (Real.log q)
  cases l : (logPoint p n logTwo x.lo).result with
  | error e => trivial
  | ok lo =>
    have boundsLo : lo.Contains (Real.log x.lo) := by
      simpa [Eval.Fits, l, Encloses] using loFit
    simp only [Except.bind]
    split
    · rename_i same
      have qeq : q = x.lo := le_antisymm (by simpa only [same] using hq.2) hq.1
      simpa [qeq, Encloses] using boundsLo
    · cases h : (logPoint p n logTwo x.hi).result with
      | error e => trivial
      | ok hi =>
        have boundsHi : hi.Contains (Real.log x.hi) := by
          simpa [Eval.Fits, h, Encloses] using hiFit
        change Encloses (round p lo.lo hi.hi) (Real.log q)
        exact round_encloses p (boundsLo.1.trans (Real.log_le_log loReal hq.1))
          ((Real.log_le_log qPositive hq.2).trans boundsHi.2)

def evalLog {p : Nat} (n : Nat) (x : Eval p) : Eval p := ⟨x.result.bind (logInterval p n)⟩

theorem evalLog_fits {p n : Nat} {x : Eval p} {q : ℝ} (hq : x.Fits q) :
    (evalLog n x).Fits (Real.log q) := by
  rcases x with ⟨error | enclosure⟩
  · trivial
  · exact logInterval_sound p n hq

end CFDLean.Exec.E1.Interval
