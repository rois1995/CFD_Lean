import CFDLeanFP.Binary64.StandardModel
import CFDLeanFP.Binary64.Overflow

/-! FP-1 controls C1–C8: each is one small closed `decide +kernel` check on core `Float` and the accepted decoder
`CFDLean.Exec.E1.value`. C3–C5 are also instances of the FP-1b and FP-1c statements they illustrate. -/
namespace CFDLeanFP.Binary64

open CFDLean.Exec.E1

-- C1: 0.1 + 0.2 rounds to the word 0x3FD3333333333334 (RNE), not to 0.3 = 0x3FD3333333333333.
theorem c1_point_one_add_point_two :
    (Float.ofBits 0x3FB999999999999A + Float.ofBits 0x3FC999999999999A).toBits = 0x3FD3333333333334 := by
  decide +kernel

-- C2: subnormal addition is exact (the eta = 0 case): 2^-1074 + 2^-1074 = 2^-1073.
theorem c2_subnormal_add_exact :
    value (Float.ofBits 1 + Float.ofBits 1) = some ((2 : Rat) ^ (-1073 : Int)) := by
  decide +kernel

-- C3: subnormal product needs eta. (3*2^-1074) * 0.5 = 1.5*2^-1074 rounds (ties to even) to 2*2^-1074.
-- Error 2^-1075 = eta; relative error 1/3 > u.
theorem c3_subnormal_mul :
    value (Float.ofBits 3 * Float.ofBits 0x3FE0000000000000) = some ((2 : Rat) ^ (-1073 : Int)) := by
  decide +kernel

-- C4: subnormal quotient needs eta. (3*2^-1074) / 2 rounds to 2*2^-1074 as well.
theorem c4_subnormal_div :
    value (Float.ofBits 3 / Float.ofBits 0x4000000000000000) = some ((2 : Rat) ^ (-1073 : Int)) := by
  decide +kernel

-- C5 (negative): 2^1023 + 2^1023 = 2^1024 exceeds the largest finite value and gives +infinity.
theorem c5_overflow_add :
    (Float.ofBits 0x7FE0000000000000 + Float.ofBits 0x7FE0000000000000).isFinite = false := by
  decide +kernel

-- C6: the kernel literal 2 decodes to 2.
theorem c6_two : value (2 : Float) = some 2 := by
  decide +kernel

-- C7: the kernel max on signed zeros: if -0 ≤ +0 then +0. Both decode to 0.
theorem c7_max_signed_zero :
    value (if Float.ofBits 0x8000000000000000 ≤ Float.ofBits 0 then Float.ofBits 0
           else Float.ofBits 0x8000000000000000) = some 0 := by
  decide +kernel

-- C8: the kernel max with `a ≤ b` false and distinct values: 2 ≤ 1 is false, so the result is 2.
theorem c8_max_distinct :
    value (if Float.ofBits 0x4000000000000000 ≤ Float.ofBits 0x3FF0000000000000 then Float.ofBits 0x3FF0000000000000
           else Float.ofBits 0x4000000000000000) = some 2 := by
  decide +kernel


/-! ### C3–C5 as instances of FP-1b and FP-1c -/

theorem c3_operands : value (Float.ofBits 3) = some (3 * (2 : ℚ) ^ (-1074 : ℤ)) := by decide +kernel
theorem c3_half : value (Float.ofBits 0x3FE0000000000000) = some ((2 : ℚ) ^ (-1 : ℤ)) := by decide +kernel
theorem c4_two : value (Float.ofBits 0x4000000000000000) = some 2 := by decide +kernel
theorem c5_operand : value (Float.ofBits 0x7FE0000000000000) = some ((2 : ℚ) ^ 1023) := by decide +kernel

/-- Powers of two near the subnormal range, as multiples of `t = 2^-1075 = eta`. -/
theorem zpow_1074 : (2 : ℚ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ) := by
  rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ two_ne_zero]; ring

theorem zpow_1073 : (2 : ℚ) ^ (-1073 : ℤ) = 4 * 2 ^ (-1075 : ℤ) := by
  rw [show (-1073 : ℤ) = -1074 + 1 by norm_num, zpow_add_one₀ two_ne_zero, zpow_1074]; ring

theorem eta_eq : eta = (2 : ℚ) ^ (-1075 : ℤ) := by
  rw [eta, zpow_neg, one_div]
  norm_cast

theorem u_mul_lt {t : ℚ} (ht : 0 < t) : u * (3 * t) < t := by
  unfold u; norm_num; nlinarith

/-- C3 against FP-1b (`×`): the bound holds, the error is exactly `eta`, and `eta` is needed (`u·|a·b|` alone is
smaller than the error). -/
theorem c3_mul_error_instance :
    |(2 : ℚ) ^ (-1073 : ℤ) - 3 * (2 : ℚ) ^ (-1074 : ℤ) * (2 : ℚ) ^ (-1 : ℤ)| ≤
        u * |3 * (2 : ℚ) ^ (-1074 : ℤ) * (2 : ℚ) ^ (-1 : ℤ)| + eta ∧
      |(2 : ℚ) ^ (-1073 : ℤ) - 3 * (2 : ℚ) ^ (-1074 : ℤ) * (2 : ℚ) ^ (-1 : ℤ)| = eta ∧
      u * |3 * (2 : ℚ) ^ (-1074 : ℤ) * (2 : ℚ) ^ (-1 : ℤ)| < |(2 : ℚ) ^ (-1073 : ℤ) - 3 * (2 : ℚ) ^ (-1074 : ℤ) * (2 : ℚ) ^ (-1 : ℤ)| := by
  refine ⟨mul_error c3_operands c3_half c3_subnormal_mul, ?_, ?_⟩ <;>
    have ht : (0 : ℚ) < 2 ^ (-1075 : ℤ) := zpow_pos (by norm_num) _ <;>
    rw [zpow_1073, zpow_1074]
  · rw [eta_eq, show 4 * (2 : ℚ) ^ (-1075 : ℤ) - 3 * (2 * 2 ^ (-1075 : ℤ)) * (2 : ℚ) ^ (-1 : ℤ) = 2 ^ (-1075 : ℤ) by ring,
      abs_of_pos ht]
  · rw [show 4 * (2 : ℚ) ^ (-1075 : ℤ) - 3 * (2 * 2 ^ (-1075 : ℤ)) * (2 : ℚ) ^ (-1 : ℤ) = 2 ^ (-1075 : ℤ) by ring,
      show 3 * (2 * (2 : ℚ) ^ (-1075 : ℤ)) * (2 : ℚ) ^ (-1 : ℤ) = 3 * 2 ^ (-1075 : ℤ) by ring,
      abs_of_pos ht, abs_of_pos (by positivity)]
    exact u_mul_lt ht

/-- C4 against FP-1b (`÷`): the same, for the quotient by two. -/
theorem c4_div_error_instance :
    |(2 : ℚ) ^ (-1073 : ℤ) - 3 * (2 : ℚ) ^ (-1074 : ℤ) / 2| ≤ u * |3 * (2 : ℚ) ^ (-1074 : ℤ) / 2| + eta ∧
      |(2 : ℚ) ^ (-1073 : ℤ) - 3 * (2 : ℚ) ^ (-1074 : ℤ) / 2| = eta ∧
      u * |3 * (2 : ℚ) ^ (-1074 : ℤ) / 2| < |(2 : ℚ) ^ (-1073 : ℤ) - 3 * (2 : ℚ) ^ (-1074 : ℤ) / 2| := by
  refine ⟨div_error c3_operands c4_two (by norm_num) c4_subnormal_div, ?_, ?_⟩ <;>
    have ht : (0 : ℚ) < 2 ^ (-1075 : ℤ) := zpow_pos (by norm_num) _ <;>
    rw [zpow_1073, zpow_1074]
  · rw [eta_eq, show 4 * (2 : ℚ) ^ (-1075 : ℤ) - 3 * (2 * 2 ^ (-1075 : ℤ)) / 2 = 2 ^ (-1075 : ℤ) by ring,
      abs_of_pos ht]
  · rw [show 4 * (2 : ℚ) ^ (-1075 : ℤ) - 3 * (2 * 2 ^ (-1075 : ℤ)) / 2 = 2 ^ (-1075 : ℤ) by ring,
      show 3 * (2 * (2 : ℚ) ^ (-1075 : ℤ)) / 2 = 3 * 2 ^ (-1075 : ℤ) by ring,
      abs_of_pos ht, abs_of_pos (by positivity)]
    exact u_mul_lt ht

/-- C5 against FP-1c (`+`): the hypothesis `|a + b| ≤ maxFinite` fails, and the sum is infinite. -/
theorem c5_add_isFinite_instance :
    ¬ |(2 : ℚ) ^ 1023 + 2 ^ 1023| ≤ maxFinite ∧
      (Float.ofBits 0x7FE0000000000000 + Float.ofBits 0x7FE0000000000000).isFinite = false := by
  refine ⟨?_, c5_overflow_add⟩
  have hs : (0 : ℚ) < 2 ^ 971 := by positivity
  rw [abs_of_pos (by positivity), maxFinite, not_le,
    show (2 : ℚ) ^ 1023 + 2 ^ 1023 = 2 ^ 53 * 2 ^ 971 by rw [← pow_add, ← two_mul, ← pow_succ']]
  exact mul_lt_mul_of_pos_right (by norm_num) hs

end CFDLeanFP.Binary64
