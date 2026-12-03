import CFDLeanFP.Binary64.Bridge
import CFDLeanFP.Binary64.Exact

/-! FP-1b: the standard model for core `Float` `+ − × ÷` with `u = 2^-53`, `eta = 0` for `+ −` and `eta = 2^-1075`
for `× ÷`. Statements over core `Float`, `CFDLean.Exec.E1.value` and `ℚ`; each real corollary (suffix `_real`) is
bound under FP-1b. `−` goes through `float_sub_eq_add_neg` and FP-1d negation. -/
namespace CFDLeanFP.Binary64

open FloatLib.Floats.Formats.BinaryInterchange
open CFDLean.Exec

/-- **FP-1b** (`+`): no underflow term. -/
theorem add_error {x y : Float} {a b c : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (hc : E1.value (x + y) = some c) : |c - (a + b)| ≤ u * |a + b| := by
  have hC := cast_value_eq_toReal hc
  have hfin := model_isFinite hc
  change (c : ℝ) = Model.toReal (M (x + y)) at hC
  rw [model_add (isFinite_of_value hx) (isFinite_of_value hy)] at hC hfin
  have key := Model.abs_toReal_add_sub_le_unitRoundoffAt _ _ (by decide) hfin
  rw [← hC, ← cast_M hx, ← cast_M hy, ← cast_u] at key
  exact_mod_cast key

/-- **FP-1b** (`−`), through `x - y = x + -y` and exact negation. -/
theorem sub_error {x y : Float} {a b c : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (hc : E1.value (x - y) = some c) : |c - (a - b)| ≤ u * |a - b| := by
  rw [float_sub_eq_add_neg] at hc
  simpa [sub_eq_add_neg] using add_error hx (value_neg hy) hc

/-- **FP-1b** (`×`). -/
theorem mul_error {x y : Float} {a b c : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (hc : E1.value (x * y) = some c) : |c - a * b| ≤ u * |a * b| + eta := by
  have hC := cast_value_eq_toReal hc
  have hfin := model_isFinite hc
  change (c : ℝ) = Model.toReal (M (x * y)) at hC
  rw [model_mul (isFinite_of_value hx) (isFinite_of_value hy)] at hC hfin
  rw [Model.toReal_mul_eq_roundAt _ _ (by decide) hfin] at hC
  have key := Model.abs_roundAt_sub_le_unitRoundoffAt FloatFormat.binary64 (Model.toReal (M x) * Model.toReal (M y))
  rw [← hC, ← cast_M hx, ← cast_M hy, ← cast_u, ← cast_eta] at key
  exact_mod_cast key

/-- **FP-1b** (`÷`). `b ≠ 0` also follows from the finite result; it is kept as a hypothesis. -/
theorem div_error {x y : Float} {a b c : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (hb : b ≠ 0) (hc : E1.value (x / y) = some c) : |c - a / b| ≤ u * |a / b| + eta := by
  -- The frozen statement keeps `b ≠ 0`; the proof does not need it.
  have _ := hb
  have hC := cast_value_eq_toReal hc
  have hfin := model_isFinite hc
  change (c : ℝ) = Model.toReal (M (x / y)) at hC
  rw [model_div (isFinite_of_value hx) (isFinite_of_value hy)] at hC hfin
  rw [Model.toReal_div_eq_roundAt _ _ (by decide) (model_isFinite hy) hfin] at hC
  have key := Model.abs_roundAt_sub_le_unitRoundoffAt FloatFormat.binary64 (Model.toReal (M x) / Model.toReal (M y))
  rw [← hC, ← cast_M hx, ← cast_M hy, ← cast_u, ← cast_eta] at key
  exact_mod_cast key

/-! ### Real corollaries (bound under FP-1b) -/

theorem add_error_real {x y : Float} {a b c : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (hc : E1.value (x + y) = some c) : |(c : ℝ) - ((a : ℝ) + b)| ≤ (u : ℝ) * |(a : ℝ) + b| := by
  exact_mod_cast add_error hx hy hc

theorem sub_error_real {x y : Float} {a b c : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (hc : E1.value (x - y) = some c) : |(c : ℝ) - ((a : ℝ) - b)| ≤ (u : ℝ) * |(a : ℝ) - b| := by
  exact_mod_cast sub_error hx hy hc

theorem mul_error_real {x y : Float} {a b c : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (hc : E1.value (x * y) = some c) : |(c : ℝ) - (a : ℝ) * b| ≤ (u : ℝ) * |(a : ℝ) * b| + eta := by
  exact_mod_cast mul_error hx hy hc

theorem div_error_real {x y : Float} {a b c : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (hb : b ≠ 0) (hc : E1.value (x / y) = some c) : |(c : ℝ) - (a : ℝ) / b| ≤ (u : ℝ) * |(a : ℝ) / b| + eta := by
  exact_mod_cast div_error hx hy hb hc

end CFDLeanFP.Binary64
