import CFDLeanFP.Binary64.Bridge
import CFDLeanFP.Binary64.Exact

/-! FP-1c: an exact result of magnitude at most `maxFinite` gives a finite core `Float` result. Statements over core
`Float`, `CFDLean.Exec.E1.value` and `ℚ`; each real corollary (suffix `_real`) is bound under FP-1c. -/
namespace CFDLeanFP.Binary64

open FloatLib.Floats.Formats.BinaryInterchange
open CFDLean.Exec

/-- **FP-1c** (`+`). -/
theorem add_isFinite {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (h : |a + b| ≤ maxFinite) : (x + y).isFinite = true := by
  rw [← model_isFinite_iff, model_add (isFinite_of_value hx) (isFinite_of_value hy)]
  apply Model.isFinite_add_of_abs_toReal_add_le_posMaxFinite _ _ (by decide) (model_isFinite hx) (model_isFinite hy)
  rw [← cast_M hx, ← cast_M hy, ← cast_maxFinite]
  exact_mod_cast h

/-- **FP-1c** (`−`), through `x - y = x + -y` and exact negation. -/
theorem sub_isFinite {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (h : |a - b| ≤ maxFinite) : (x - y).isFinite = true := by
  rw [float_sub_eq_add_neg]
  exact add_isFinite hx (value_neg hy) (by simpa [sub_eq_add_neg] using h)

/-- **FP-1c** (`×`). -/
theorem mul_isFinite {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (h : |a| * |b| ≤ maxFinite) : (x * y).isFinite = true := by
  rw [← model_isFinite_iff, model_mul (isFinite_of_value hx) (isFinite_of_value hy)]
  apply Model.isFinite_mul_of_abs_mul_le_posMaxFinite _ _ (by decide) (model_isFinite hx) (model_isFinite hy)
  rw [← cast_M hx, ← cast_M hy, ← cast_maxFinite]
  exact_mod_cast h

/-- **FP-1c** (`÷`). -/
theorem div_isFinite {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (hb : b ≠ 0) (h : |a / b| ≤ maxFinite) : (x / y).isFinite = true := by
  rw [← model_isFinite_iff, model_div (isFinite_of_value hx) (isFinite_of_value hy)]
  apply Model.isFinite_div_of_abs_div_le_posMaxFinite _ _ (by decide) (model_isFinite hx) (model_isFinite hy)
    (isZero_eq_false hy hb)
  rw [← cast_M hx, ← cast_M hy, ← cast_maxFinite]
  exact_mod_cast h

/-! ### Real corollaries (bound under FP-1c) -/

theorem add_isFinite_real {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (h : |(a : ℝ) + b| ≤ maxFinite) : (x + y).isFinite = true :=
  add_isFinite hx hy (by exact_mod_cast h)

theorem sub_isFinite_real {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (h : |(a : ℝ) - b| ≤ maxFinite) : (x - y).isFinite = true :=
  sub_isFinite hx hy (by exact_mod_cast h)

theorem mul_isFinite_real {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (h : |(a : ℝ)| * |(b : ℝ)| ≤ maxFinite) : (x * y).isFinite = true :=
  mul_isFinite hx hy (by exact_mod_cast h)

theorem div_isFinite_real {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (hb : b ≠ 0) (h : |(a : ℝ) / b| ≤ maxFinite) : (x / y).isFinite = true :=
  div_isFinite hx hy hb (by exact_mod_cast h)

end CFDLeanFP.Binary64
