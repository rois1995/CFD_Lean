import CFDLean.Exec.E1.Binary64
import CFDLean.Exec.Arithmetic
import CFDLeanFP.Binary64.Constants
import FloatLib.Floats.Formats.IEEE754.Native.Roundoff
import FloatLib.Floats.Formats.BinaryInterchange.Model.RealSemantics

/-! FP-1 comparator challenge: the frozen statements FP-1a–FP-1d (with their real corollaries) and the controls
C1–C8 with the C3–C5 theorem instances, each with `sorry`. The solution module is `CFDLeanFP`. The trusted
definitions are `CFDLean.Exec.E1.value`, the `Scalar Float` instance and the constants `u`, `eta`, `maxFinite`. -/
set_option warningAsError false

namespace CFDLeanFP.Binary64

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.ExecFloat
open CFDLean.Exec
open CFDLean.Exec.E1


/-! ### FP1a -/

theorem value_toReal_ofFloat (x : Float) (hx : x.isFinite = true) :
    ∃ a : ℚ, CFDLean.Exec.E1.value x = some a ∧
      (a : ℝ) = Model.toReal (Binary.toModel (Binary.ofFloat x : FloatLib.Floats.Binary64)) := sorry


/-! ### FP1b-add -/

theorem add_error {x y : Float} {a b c : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (hc : E1.value (x + y) = some c) : |c - (a + b)| ≤ u * |a + b| := sorry

theorem add_error_real {x y : Float} {a b c : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (hc : E1.value (x + y) = some c) : |(c : ℝ) - ((a : ℝ) + b)| ≤ (u : ℝ) * |(a : ℝ) + b| := sorry


/-! ### FP1b-sub -/

theorem sub_error {x y : Float} {a b c : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (hc : E1.value (x - y) = some c) : |c - (a - b)| ≤ u * |a - b| := sorry

theorem sub_error_real {x y : Float} {a b c : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (hc : E1.value (x - y) = some c) : |(c : ℝ) - ((a : ℝ) - b)| ≤ (u : ℝ) * |(a : ℝ) - b| := sorry


/-! ### FP1b-mul -/

theorem mul_error {x y : Float} {a b c : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (hc : E1.value (x * y) = some c) : |c - a * b| ≤ u * |a * b| + eta := sorry

theorem mul_error_real {x y : Float} {a b c : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (hc : E1.value (x * y) = some c) : |(c : ℝ) - (a : ℝ) * b| ≤ (u : ℝ) * |(a : ℝ) * b| + eta := sorry


/-! ### FP1b-div -/

theorem div_error {x y : Float} {a b c : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (hb : b ≠ 0) (hc : E1.value (x / y) = some c) : |c - a / b| ≤ u * |a / b| + eta := sorry

theorem div_error_real {x y : Float} {a b c : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (hb : b ≠ 0) (hc : E1.value (x / y) = some c) : |(c : ℝ) - (a : ℝ) / b| ≤ (u : ℝ) * |(a : ℝ) / b| + eta := sorry


/-! ### FP1c-add -/

theorem add_isFinite {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (h : |a + b| ≤ maxFinite) : (x + y).isFinite = true := sorry

theorem add_isFinite_real {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (h : |(a : ℝ) + b| ≤ maxFinite) : (x + y).isFinite = true := sorry


/-! ### FP1c-sub -/

theorem sub_isFinite {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (h : |a - b| ≤ maxFinite) : (x - y).isFinite = true := sorry

theorem sub_isFinite_real {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (h : |(a : ℝ) - b| ≤ maxFinite) : (x - y).isFinite = true := sorry


/-! ### FP1c-mul -/

theorem mul_isFinite {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (h : |a| * |b| ≤ maxFinite) : (x * y).isFinite = true := sorry

theorem mul_isFinite_real {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (h : |(a : ℝ)| * |(b : ℝ)| ≤ maxFinite) : (x * y).isFinite = true := sorry


/-! ### FP1c-div -/

theorem div_isFinite {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (hb : b ≠ 0) (h : |a / b| ≤ maxFinite) : (x / y).isFinite = true := sorry

theorem div_isFinite_real {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b)
    (hb : b ≠ 0) (h : |(a : ℝ) / b| ≤ maxFinite) : (x / y).isFinite = true := sorry


/-! ### FP1d -/

theorem value_neg {x : Float} {a : ℚ} (hx : E1.value x = some a) : E1.value (-x) = some (-a) := sorry

theorem value_abs {x : Float} {a : ℚ} (hx : E1.value x = some a) : E1.value (Float.abs x) = some |a| := sorry

theorem le_iff {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b) :
    x ≤ y ↔ a ≤ b := sorry

theorem value_max {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b) :
    E1.value (Scalar.max x y) = some (max a b) := sorry

theorem value_two : E1.value (Scalar.two : Float) = some 2 := sorry

theorem value_neg_real {x : Float} {a : ℚ} (hx : E1.value x = some a) :
    (E1.value (-x)).map (fun q : ℚ => (q : ℝ)) = some (-(a : ℝ)) := sorry

theorem value_abs_real {x : Float} {a : ℚ} (hx : E1.value x = some a) :
    (E1.value (Float.abs x)).map (fun q : ℚ => (q : ℝ)) = some |(a : ℝ)| := sorry

theorem le_iff_real {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b) :
    x ≤ y ↔ (a : ℝ) ≤ (b : ℝ) := sorry

theorem value_max_real {x y : Float} {a b : ℚ} (hx : E1.value x = some a) (hy : E1.value y = some b) :
    (E1.value (Scalar.max x y)).map (fun q : ℚ => (q : ℝ)) = some (max (a : ℝ) (b : ℝ)) := sorry

theorem value_two_real : (E1.value (Scalar.two : Float)).map (fun q : ℚ => (q : ℝ)) = some 2 := sorry


/-! ### controls -/

theorem c1_point_one_add_point_two :
    (Float.ofBits 0x3FB999999999999A + Float.ofBits 0x3FC999999999999A).toBits = 0x3FD3333333333334 := sorry

theorem c2_subnormal_add_exact :
    value (Float.ofBits 1 + Float.ofBits 1) = some ((2 : Rat) ^ (-1073 : Int)) := sorry

theorem c3_subnormal_mul :
    value (Float.ofBits 3 * Float.ofBits 0x3FE0000000000000) = some ((2 : Rat) ^ (-1073 : Int)) := sorry

theorem c4_subnormal_div :
    value (Float.ofBits 3 / Float.ofBits 0x4000000000000000) = some ((2 : Rat) ^ (-1073 : Int)) := sorry

theorem c5_overflow_add :
    (Float.ofBits 0x7FE0000000000000 + Float.ofBits 0x7FE0000000000000).isFinite = false := sorry

theorem c6_two : value (2 : Float) = some 2 := sorry

theorem c7_max_signed_zero :
    value (if Float.ofBits 0x8000000000000000 ≤ Float.ofBits 0 then Float.ofBits 0
           else Float.ofBits 0x8000000000000000) = some 0 := sorry

theorem c8_max_distinct :
    value (if Float.ofBits 0x4000000000000000 ≤ Float.ofBits 0x3FF0000000000000 then Float.ofBits 0x3FF0000000000000
           else Float.ofBits 0x4000000000000000) = some 2 := sorry

theorem c3_mul_error_instance :
    |(2 : ℚ) ^ (-1073 : ℤ) - 3 * (2 : ℚ) ^ (-1074 : ℤ) * (2 : ℚ) ^ (-1 : ℤ)| ≤
        u * |3 * (2 : ℚ) ^ (-1074 : ℤ) * (2 : ℚ) ^ (-1 : ℤ)| + eta ∧
      |(2 : ℚ) ^ (-1073 : ℤ) - 3 * (2 : ℚ) ^ (-1074 : ℤ) * (2 : ℚ) ^ (-1 : ℤ)| = eta ∧
      u * |3 * (2 : ℚ) ^ (-1074 : ℤ) * (2 : ℚ) ^ (-1 : ℤ)| < |(2 : ℚ) ^ (-1073 : ℤ) - 3 * (2 : ℚ) ^ (-1074 : ℤ) * (2 : ℚ) ^ (-1 : ℤ)| := sorry

theorem c4_div_error_instance :
    |(2 : ℚ) ^ (-1073 : ℤ) - 3 * (2 : ℚ) ^ (-1074 : ℤ) / 2| ≤ u * |3 * (2 : ℚ) ^ (-1074 : ℤ) / 2| + eta ∧
      |(2 : ℚ) ^ (-1073 : ℤ) - 3 * (2 : ℚ) ^ (-1074 : ℤ) / 2| = eta ∧
      u * |3 * (2 : ℚ) ^ (-1074 : ℤ) / 2| < |(2 : ℚ) ^ (-1073 : ℤ) - 3 * (2 : ℚ) ^ (-1074 : ℤ) / 2| := sorry

theorem c5_add_isFinite_instance :
    ¬ |(2 : ℚ) ^ 1023 + 2 ^ 1023| ≤ maxFinite ∧
      (Float.ofBits 0x7FE0000000000000 + Float.ofBits 0x7FE0000000000000).isFinite = false := sorry


end CFDLeanFP.Binary64
