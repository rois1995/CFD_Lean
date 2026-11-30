-- SCRATCH SKETCH for references/FP-a-priori-feasibility.md (Q3). Not part of any lakefile target.
-- It intentionally contains `sorry`. Checked in a scratch project on Lean v4.36.0 + Mathlib fc4f59e5:
-- the file elaborates in about 7 s; `add_isRNE` depends on sorryAx through the four lemmas marked below.
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic

/-!
Q3 sketch: binary64 addition in Lean core's logical `Float.Model` (v4.36.0) is
round-to-nearest-even of the exact rational sum, as long as the result is finite.

Decoder: the same as the repo's `CFDLean.Exec.E1.value` (Float -> Option Rat).
-/

open Float.Model Float.Model.UnpackedFloat

namespace Sketch

/-- Same as `CFDLean.Exec.E1.unpackedValue`. -/
def uval : UnpackedFloat → Option ℚ
  | .zero _ => some 0
  | .finite sign mantissa exponent _ =>
    let magnitude := (mantissa : ℚ) * (2 : ℚ) ^ exponent
    some (match sign with | .positive => magnitude | .negative => -magnitude)
  | .infinity _ | .notANumber => none

/-- Same as `CFDLean.Exec.E1.value`. -/
def value (x : Float) : Option ℚ := uval x.toModel.unpack

/-- Points `m * 2^e` with `|m| < 2^p` and `emin ≤ e` (no upper exponent bound). -/
def OnGrid (p : ℕ) (emin : ℤ) (q : ℚ) : Prop :=
  ∃ m e : ℤ, |m| < 2 ^ p ∧ emin ≤ e ∧ q = m * (2 : ℚ) ^ e

/-- binary64 round-to-nearest, ties-to-even, with unbounded exponent range
(IEEE 754 §4.3.1 / §7.4: overflow is decided after rounding). In a tie, the chosen
point has an even significand, i.e. lies on the precision-52 grid. -/
def IsRNE64 (r q : ℚ) : Prop :=
  OnGrid 53 (-1074) q ∧
  (∀ g, OnGrid 53 (-1074) g → |r - q| ≤ |r - g|) ∧
  (∀ g, OnGrid 53 (-1074) g → g ≠ q → |r - g| = |r - q| → OnGrid 52 (-1073) q)

/-! ### Pieces that are provable directly -/

/-- Kernel-level: the logical model computes. `decide +kernel` evaluates core `Float` addition
without `native_decide` (no compiled code trusted). -/
example : (0.1 : Float) + 0.2 = Float.ofBits 0x3FD3333333333334 := by decide +kernel
example : value ((0.1 : Float) + 0.2) = some (5404319552844596 / 2 ^ 54) := by decide +kernel
example : (1e308 : Float) + 1e308 = Float.inf := by decide +kernel

/-- The repeated sticky shift divides the mantissa. -/
theorem shiftRight_mantissa (em : ExtendedMantissa) (n : ℕ) :
    (em >>> n).mantissa = em.mantissa / 2 ^ n := by
  induction n generalizing em with
  | zero => simp [HShiftRight.hShiftRight, Nat.repeat]
  | succ n ih =>
    change (Nat.repeat ExtendedMantissa.shiftRightOne (n+1) em).mantissa = _
    simp only [Nat.repeat]
    change (ExtendedMantissa.shiftRightOne (em >>> n)).mantissa = _
    simp only [ExtendedMantissa.shiftRightOne, ih, Nat.div_div_eq_div_mul, Nat.pow_succ]

/-! ### Hard lemmas (left as `sorry` in this sketch) -/

/-- (B) The core rounding routine is RNE on the unbounded-exponent grid. Needs the round/sticky
bit invariant of `>>>` (relating `roundBit`/`stickyBit` to `m mod 2^n` vs `2^(n-1)`), the
`targetExponent` arithmetic (`Nat.log2`), and the carry re-shift. -/
theorem round_isRNE (s : Sign) (m : ℕ) (e : ℤ) (hm : 0 < m) :
    ∃ q, uval (UnpackedFloat.round Format.binary64 s m e) = some q ∧
      IsRNE64 (s.apply (m : ℤ) * (2 : ℚ) ^ e) q := by
  sorry

/-- (A) Bit-level round trip: `unpack ∘ pack` is the identity on values, and a finite
`Float.Model.add` result means the rounded value did not overflow. Needs `BitVec` reasoning
about `packComponents`/`extractLsb'` and the `targetExponent` canonical form.
NB: false for an arbitrary `u` (e.g. `.finite .positive 1 0 _` packs to the subnormal `2^-1074`);
`pack` is only meaningful on canonical (rounded) inputs, so the hypothesis names the producer. -/
theorem uval_unpack_pack_of_isFinite (a b : Float.Model)
    (hfin : (Float.Model.pack (UnpackedFloat.add Format.binary64 a.unpack b.unpack)).isFinite
      = true) :
    uval (Float.Model.pack (UnpackedFloat.add Format.binary64 a.unpack b.unpack)).unpack =
      uval (UnpackedFloat.add Format.binary64 a.unpack b.unpack) := by
  sorry

/-- The counterexample to the unrestricted round trip, checked by the kernel. -/
example : uval (Float.Model.pack (.finite .positive 1 0 (by decide))).unpack = some (2 ^ (-1074 : ℤ)) := by
  decide +kernel

/-- (C) `normalize` of a nonzero aligned integer sum reduces to `round` (case split on sign). -/
theorem normalize_isRNE (M : ℤ) (e : ℤ) (z : Sign) :
    ∃ q, uval (UnpackedFloat.normalize Format.binary64 M e z) = some q ∧
      IsRNE64 ((M : ℚ) * (2 : ℚ) ^ e) q := by
  sorry

/-- (D) Decoded finite words lie on the binary64 grid. -/
theorem uval_unpack_onGrid (b : BitVec 64) {q : ℚ}
    (h : uval (UnpackedFloat.unpack Format.binary64 b) = some q) : OnGrid 53 (-1074) q := by
  sorry

theorem isRNE_self {q : ℚ} (hq : OnGrid 53 (-1074) q) : IsRNE64 q q := by
  refine ⟨hq, fun g _ => by simp, fun g _ hne hd => ?_⟩
  simp only [sub_self, abs_zero, abs_eq_zero, sub_eq_zero] at hd
  exact absurd hd.symm hne

theorem signed_val (s : Sign) (m : ℕ) (e : ℤ) :
    (match s with | .positive => (m : ℚ) * 2 ^ e | .negative => -((m : ℚ) * 2 ^ e)) =
      ((s.apply (m : ℤ) : ℤ) : ℚ) * 2 ^ e := by
  cases s <;> simp [Sign.apply]

theorem shift_val (m : ℕ) (e e₀ : ℤ) (h : e₀ ≤ e) :
    (((m <<< (e - e₀).toNat : ℕ) : ℤ) : ℚ) * (2 : ℚ) ^ e₀ = (m : ℚ) * 2 ^ e := by
  rw [Nat.shiftLeft_eq]
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2
  omega

/-- The target statement, reduced to (A), (C), (D). -/
theorem add_isRNE (x y : Float) (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hs : (x + y).isFinite = true) :
    ∃ a b s, value x = some a ∧ value y = some b ∧ value (x + y) = some s ∧
      IsRNE64 (a + b) s := by
  have hsum : (x + y).toModel =
      Float.Model.pack (UnpackedFloat.add Format.binary64 x.toModel.unpack y.toModel.unpack) := rfl
  have hs' : (Float.Model.pack
      (UnpackedFloat.add Format.binary64 x.toModel.unpack y.toModel.unpack)).isFinite = true := by
    rw [← hsum]; exact hs
  have hgx := fun q => uval_unpack_onGrid x.toModel.toBits.toBitVec (q := q)
  have hgy := fun q => uval_unpack_onGrid y.toModel.toBits.toBitVec (q := q)
  have hxf : x.toModel.unpack.isFinite = true := hx
  have hyf : y.toModel.unpack.isFinite = true := hy
  unfold value
  rw [hsum, uval_unpack_pack_of_isFinite _ _ hs']
  change ∀ q, uval x.toModel.unpack = some q → _ at hgx
  change ∀ q, uval y.toModel.unpack = some q → _ at hgy
  generalize x.toModel.unpack = u at hgx hxf ⊢
  generalize y.toModel.unpack = v at hgy hyf ⊢
  cases u with
  | infinity _ => simp [UnpackedFloat.isFinite] at hxf
  | notANumber => simp [UnpackedFloat.isFinite] at hxf
  | zero s₁ =>
    cases v with
    | infinity _ => simp [UnpackedFloat.isFinite] at hyf
    | notANumber => simp [UnpackedFloat.isFinite] at hyf
    | zero s₂ =>
      refine ⟨0, 0, 0, rfl, rfl, ?_, ?_⟩
      · cases s₁ <;> cases s₂ <;> rfl
      · simpa using isRNE_self (q := 0) ⟨0, 0, by norm_num, by norm_num, by simp⟩
    | finite s₂ m₂ e₂ h₂ =>
      refine ⟨0, _, _, rfl, rfl, rfl, ?_⟩
      simpa using isRNE_self (hgy _ rfl)
  | finite s₁ m₁ e₁ h₁ =>
    cases v with
    | infinity _ => simp [UnpackedFloat.isFinite] at hyf
    | notANumber => simp [UnpackedFloat.isFinite] at hyf
    | zero s₂ =>
      refine ⟨_, 0, _, rfl, rfl, rfl, ?_⟩
      simpa using isRNE_self (hgx _ rfl)
    | finite s₂ m₂ e₂ h₂ =>
      obtain ⟨q, hq, hr⟩ := normalize_isRNE
        (s₁.apply ((m₁ <<< (e₁ - min e₁ e₂).toNat : ℕ) : ℤ) +
          s₂.apply ((m₂ <<< (e₂ - min e₁ e₂).toNat : ℕ) : ℤ)) (min e₁ e₂) .positive
      refine ⟨_, _, q, rfl, rfl, hq, ?_⟩
      rw [signed_val, signed_val]
      convert hr using 1
      have k₁ := shift_val m₁ e₁ (min e₁ e₂) (min_le_left _ _)
      have k₂ := shift_val m₂ e₂ (min e₁ e₂) (min_le_right _ _)
      cases s₁ <;> cases s₂ <;> simp only [Sign.apply] at k₁ k₂ ⊢ <;> push_cast at k₁ k₂ ⊢ <;>
        first | linear_combination k₁ + k₂ | linear_combination -k₁ + k₂ |
          linear_combination k₁ - k₂ | linear_combination -k₁ - k₂

end Sketch

#print axioms Sketch.shiftRight_mantissa
#print axioms Sketch.add_isRNE
