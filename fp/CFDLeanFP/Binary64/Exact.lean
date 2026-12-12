import CFDLean.Exec.Arithmetic
import CFDLeanFP.Binary64.Decode
import CFDLeanFP.Binary64.SubAsAddNeg

/-! FP-1d: negation, `Float.abs`, the order, the kernel `max` and the literal two are exact on finite core `Float`
values. The statements use only core `Float`, `CFDLean.Exec.E1.value` and `ℚ` (binding rule 2 of the freeze).
The order is proved directly on Lean's unpacked binary64 values; FloatLib has no lemma for core `Float.le`. -/
namespace CFDLeanFP.Binary64

open Float.Model (UnpackedFloat Format)
open CFDLean.Exec

/-! ### The decoder on unpacked values -/

/-- The value that `E1.value` reads from an unpacked float. -/
def unpackedRat : UnpackedFloat → Option ℚ
  | .zero _ => some 0
  | .finite sign mantissa exponent _ =>
    some (match sign with
      | .positive => (mantissa : ℚ) * (2 : ℚ) ^ exponent
      | .negative => -((mantissa : ℚ) * (2 : ℚ) ^ exponent))
  | .infinity _ | .notANumber => none

theorem value_eq_unpackedRat (x : Float) : E1.value x = unpackedRat x.toModel.unpack := by
  rw [value_eq_match]
  cases x.toModel.unpack <;> rfl

/-- The shape of a finite unpacked binary64 value: normal mantissas have the implicit bit, subnormals have the least
exponent. -/
def Canon (m : Nat) (e : Int) : Prop := m < 2 ^ 53 ∧ -1074 ≤ e ∧ (m < 2 ^ 52 → e = -1074)

theorem canon_of_unpack {b : BitVec 64} {s : UnpackedFloat.Sign} {m : Nat} {e : Int} {hm : 0 < m}
    (h : UnpackedFloat.unpack Format.binary64 b = .finite s m e hm) : Canon m e := by
  have hM := (UnpackedFloat.unpackMantissa (spec := Format.binary64) b).isLt
  have hE := (UnpackedFloat.unpackExponent (spec := Format.binary64) b).isLt
  have hb : Format.binary64.exponentBias = 1023 := rfl
  unfold UnpackedFloat.unpack at h
  simp only at h
  split_ifs at h with h1 h2 h3 h4
  · cases h
    have he : (UnpackedFloat.unpackExponent (spec := Format.binary64) b).toNat = 0 := by rw [h3]; rfl
    simp only [Format.binary64] at hM
    simp only [Canon, he, hb]
    omega
  · cases h
    have he : (UnpackedFloat.unpackExponent (spec := Format.binary64) b).toNat ≠ 0 := fun h0 =>
      h3 (BitVec.eq_of_toNat_eq (by simpa using h0))
    have he' : (UnpackedFloat.unpackExponent (spec := Format.binary64) b).toNat ≠ 2047 := fun h0 =>
      h1 (BitVec.eq_of_toNat_eq (by simpa using h0))
    have hA : (1#1 ++ UnpackedFloat.unpackMantissa (spec := Format.binary64) b).toNat =
        2 ^ 52 + (UnpackedFloat.unpackMantissa (spec := Format.binary64) b).toNat := by
      rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt hM]
      simp [Nat.shiftLeft_eq, Format.binary64]
    simp only [Format.binary64] at hM hE
    simp only [Canon, hA, hb]
    omega

theorem lt_of_exp_lt {m₁ m₂ : Nat} {e₁ e₂ : Int} (h₁ : Canon m₁ e₁) (h₂ : Canon m₂ e₂) (he : e₁ < e₂) :
    (m₁ : ℚ) * 2 ^ e₁ < (m₂ : ℚ) * 2 ^ e₂ := by
  have hm₂ : 2 ^ 52 ≤ m₂ := by
    by_contra hc
    have := h₂.2.2 (by omega)
    have := h₁.2.1
    omega
  have hpos : (0 : ℚ) < 2 ^ e₁ := zpow_pos (by norm_num) _
  calc (m₁ : ℚ) * 2 ^ e₁ < 2 ^ 53 * 2 ^ e₁ := by
        apply mul_lt_mul_of_pos_right _ hpos
        exact_mod_cast h₁.1
    _ = 2 ^ 52 * 2 ^ (e₁ + 1) := by rw [zpow_add_one₀ (by norm_num)]; ring
    _ ≤ 2 ^ 52 * 2 ^ e₂ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ ≤ (m₂ : ℚ) * 2 ^ e₂ := by
        apply mul_le_mul_of_nonneg_right _ (zpow_pos (by norm_num) _).le
        exact_mod_cast hm₂

/-- On canonical values the lexicographic exponent-mantissa comparison of the unpacked model is the comparison of the
values. -/
theorem then_eq_compare {m₁ m₂ : Nat} {e₁ e₂ : Int} (h₁ : Canon m₁ e₁) (h₂ : Canon m₂ e₂) :
    (compare e₁ e₂).then (compare m₁ m₂) = compare ((m₁ : ℚ) * 2 ^ e₁) ((m₂ : ℚ) * 2 ^ e₂) := by
  rcases lt_trichotomy e₁ e₂ with he | rfl | he
  · rw [compare_lt_iff_lt.mpr he, compare_lt_iff_lt.mpr (lt_of_exp_lt h₁ h₂ he)]; rfl
  · rw [compare_eq_iff_eq.mpr rfl, Ordering.eq_then]
    have hpos : (0 : ℚ) < 2 ^ e₁ := zpow_pos (by norm_num) _
    rcases lt_trichotomy m₁ m₂ with hm | rfl | hm
    · rw [compare_lt_iff_lt.mpr hm,
        compare_lt_iff_lt.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast hm) hpos)]
    · rw [compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr rfl]
    · rw [compare_gt_iff_gt.mpr hm,
        compare_gt_iff_gt.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast hm) hpos)]
  · rw [compare_gt_iff_gt.mpr he, compare_gt_iff_gt.mpr (lt_of_exp_lt h₂ h₁ he)]; rfl

theorem isLE_compare (A B : ℚ) : (compare A B).isLE = true ↔ A ≤ B := by
  rcases lt_trichotomy A B with h | rfl | h
  · rw [compare_lt_iff_lt.mpr h]; simp [h.le]
  · rw [compare_eq_iff_eq.mpr rfl]; simp
  · rw [compare_gt_iff_gt.mpr h]; simp [not_le.mpr h]

theorem isLE_swap_compare (A B : ℚ) : (compare A B).swap.isLE = true ↔ B ≤ A := by
  rcases lt_trichotomy A B with h | rfl | h
  · rw [compare_lt_iff_lt.mpr h]; simp [not_le.mpr h]
  · rw [compare_eq_iff_eq.mpr rfl]; simp
  · rw [compare_gt_iff_gt.mpr h]; simp [h.le]

theorem mag_pos {m : Nat} (hm : 0 < m) (e : Int) : (0 : ℚ) < (m : ℚ) * 2 ^ e := by
  have : (0 : ℚ) < m := by exact_mod_cast hm
  positivity

/-- The order of the unpacked model agrees with the order of the decoded rationals. -/
theorem unpack_le_iff {b₁ b₂ : BitVec 64} {a b : ℚ}
    (ha : unpackedRat (UnpackedFloat.unpack Format.binary64 b₁) = some a)
    (hb : unpackedRat (UnpackedFloat.unpack Format.binary64 b₂) = some b) :
    (UnpackedFloat.unpack Format.binary64 b₁).le (UnpackedFloat.unpack Format.binary64 b₂) = true ↔ a ≤ b := by
  generalize hu₁ : UnpackedFloat.unpack Format.binary64 b₁ = u₁ at ha
  generalize hu₂ : UnpackedFloat.unpack Format.binary64 b₂ = u₂ at hb
  cases u₁ with
  | notANumber => cases ha
  | infinity s => cases ha
  | zero s₁ =>
    cases ha
    cases u₂ with
    | notANumber => cases hb
    | infinity s => cases hb
    | zero s₂ => cases hb; simp [UnpackedFloat.le, UnpackedFloat.compare]
    | finite s₂ m₂ e₂ hm₂ =>
      have := mag_pos hm₂ e₂
      cases s₂ <;> cases hb <;> simp [UnpackedFloat.le, UnpackedFloat.compare] <;> linarith
  | finite s₁ m₁ e₁ hm₁ =>
    have c₁ := canon_of_unpack hu₁
    have p₁ := mag_pos hm₁ e₁
    cases u₂ with
    | notANumber => cases hb
    | infinity s => cases hb
    | zero s₂ => cases hb; cases s₁ <;> cases ha <;> simp [UnpackedFloat.le, UnpackedFloat.compare] <;> linarith
    | finite s₂ m₂ e₂ hm₂ =>
      have c₂ := canon_of_unpack hu₂
      have p₂ := mag_pos hm₂ e₂
      cases s₁ <;> cases s₂ <;> cases ha <;> cases hb
      · simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some, then_eq_compare c₁ c₂]
        exact isLE_swap_compare _ _ |>.trans neg_le_neg_iff.symm
      · simp [UnpackedFloat.le, UnpackedFloat.compare]; linarith
      · simp [UnpackedFloat.le, UnpackedFloat.compare]; linarith
      · simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some, then_eq_compare c₁ c₂]
        exact isLE_compare _ _

/-- Core `Float` negation on the unpacked model. -/
theorem unpack_neg (x : Float) : (-x).toModel.unpack = x.toModel.unpack.neg := by
  show UnpackedFloat.unpack Format.binary64 (UInt64.ofBitVec (UnpackedFloat.pack Format.binary64 _)).toBitVec = _
  rw [unpack_pack_neg]
  exact congrArg UnpackedFloat.neg (FloatLib.Floats.Formats.BinaryInterchange.Model.unpack_pack_unpack _ _)

/-- Core `Float.abs` on the unpacked model. -/
theorem unpack_abs (x : Float) : (Float.abs x).toModel.unpack = x.toModel.unpack.abs := by
  show UnpackedFloat.unpack Format.binary64
    (UInt64.ofBitVec (UnpackedFloat.pack Format.binary64 x.toModel.unpack.abs)).toBitVec = _
  have hu := FloatLib.Floats.Formats.BinaryInterchange.Model.unpack_pack_unpack Format.binary64
    x.toModel.toBits.toBitVec
  have hn := unpack_pack_neg Format.binary64 x.toModel.unpack
  change UnpackedFloat.unpack Format.binary64 (UnpackedFloat.pack Format.binary64 x.toModel.unpack) =
    x.toModel.unpack at hu
  generalize x.toModel.unpack = v at hu hn ⊢
  cases v with
  | notANumber => exact hu
  | infinity s => cases s with | negative => rw [hu] at hn; exact hn | positive => exact hu
  | zero s => cases s with | negative => rw [hu] at hn; exact hn | positive => exact hu
  | finite s m e hm => cases s with | negative => rw [hu] at hn; exact hn | positive => exact hu

/-! ### FP-1d -/

/-- **FP-1d** (negation). -/
theorem value_neg {x : Float} {a : ℚ} (hx : E1.value x = some a) : E1.value (-x) = some (-a) := by
  rw [value_eq_unpackedRat] at hx ⊢
  rw [unpack_neg]
  generalize x.toModel.unpack = v at hx
  cases v with
  | notANumber => cases hx
  | infinity s => cases hx
  | zero s => cases hx; simp [UnpackedFloat.neg, unpackedRat]
  | finite s m e hm => cases s <;> cases hx <;> simp [UnpackedFloat.neg, unpackedRat]

/-- **FP-1d** (absolute value; `Float.abs` is the kernel `Scalar.abs`). -/
theorem value_abs {x : Float} {a : ℚ} (hx : E1.value x = some a) : E1.value (Float.abs x) = some |a| := by
  rw [value_eq_unpackedRat] at hx ⊢
  rw [unpack_abs]
  generalize x.toModel.unpack = v at hx
  cases v with
  | notANumber => cases hx
  | infinity s => cases hx
  | zero s => cases hx; simp [UnpackedFloat.abs, unpackedRat]
  | finite s m e hm =>
    have := mag_pos hm e
    cases s <;> cases hx <;> simp [UnpackedFloat.abs, unpackedRat, abs_of_pos this]

/-- **FP-1d** (order). On finite values core `≤` is the order of the decoded rationals, so `-0 ≤ +0` and `+0 ≤ -0`. -/
theorem le_iff {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b) :
    x ≤ y ↔ a ≤ b := by
  rw [value_eq_unpackedRat] at hx hy
  exact unpack_le_iff hx hy

/-- **FP-1d** (kernel `max`). `Scalar.max a b := if a ≤ b then b else a` for `Float`. -/
theorem value_max {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b) :
    E1.value (Scalar.max x y) = some (max a b) := by
  show E1.value (if x ≤ y then y else x) = _
  by_cases h : x ≤ y
  · simp only [h, ↓reduceIte]
    rw [hy, max_eq_right ((le_iff hx hy).mp h)]
  · simp only [h, ↓reduceIte]
    rw [hx, max_eq_left (le_of_lt (not_le.mp (mt (le_iff hx hy).mpr h)))]

/-- **FP-1d** (the kernel literal two). -/
theorem value_two : E1.value (Scalar.two : Float) = some 2 := by
  decide +kernel

/-! ### Real corollaries of FP-1d (bound under FP-1d) -/

theorem value_neg_real {x : Float} {a : ℚ} (hx : E1.value x = some a) :
    (E1.value (-x)).map (fun q : ℚ => (q : ℝ)) = some (-(a : ℝ)) := by
  simp [value_neg hx]

theorem value_abs_real {x : Float} {a : ℚ} (hx : E1.value x = some a) :
    (E1.value (Float.abs x)).map (fun q : ℚ => (q : ℝ)) = some |(a : ℝ)| := by
  simp [value_abs hx]

theorem le_iff_real {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b) :
    x ≤ y ↔ (a : ℝ) ≤ (b : ℝ) := by
  rw [le_iff hx hy]; exact_mod_cast Iff.rfl

theorem value_max_real {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b) :
    (E1.value (Scalar.max x y)).map (fun q : ℚ => (q : ℝ)) = some (max (a : ℝ) (b : ℝ)) := by
  simp [value_max hx hy]

theorem value_two_real : (E1.value (Scalar.two : Float)).map (fun q : ℚ => (q : ℝ)) = some 2 := by
  simp [value_two]

end CFDLeanFP.Binary64
