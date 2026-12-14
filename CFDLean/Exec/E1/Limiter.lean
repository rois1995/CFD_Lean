import CFDLean.Exec.E1.ExactStep
import CFDLean.Exec.RealScalarSign

namespace CFDLean.Exec.E1.E1M

open CFDLean.Exec

scoped instance ratScalarSign : ScalarSign ℚ where
  isPos x := decide (0 < x)

/-- A rational sign test agrees with the real sign test on the cast argument. -/
theorem cast_isPos (x : ℚ) : ScalarSign.isPos x = ScalarSign.isPos (x : ℝ) := by
  change decide (0 < x) = decide (0 < (x : ℝ))
  simp

private theorem cast_max (x y : ℚ) :
    ((Scalar.max x y : ℚ) : ℝ) = Scalar.max (x : ℝ) (y : ℝ) :=
  Rat.cast_max _ _

private theorem cast_abs (x : ℚ) : ((Scalar.abs x : ℚ) : ℝ) = Scalar.abs (x : ℝ) := by
  change ((|x| : ℚ) : ℝ) = |(x : ℝ)|
  simp

private theorem cast_two : ((Scalar.two : ℚ) : ℝ) = (Scalar.two : ℝ) := by
  change ((2 : ℚ) : ℝ) = 2
  norm_num

theorem cast_limiterSlope (L : Limiter) (a b : ℚ) :
    ((limiterSlope L a b : ℚ) : ℝ) = limiterSlope L (a : ℝ) (b : ℝ) := by
  cases L <;>
    simp [limiterSlope, Scalar.maxmodSame, Scalar.minmod, Scalar.min, cast_max, cast_two,
      cast_isPos]
  all_goals split <;> simp [cast_two]

/-- The rational Rusanov flux casts to the real flux, by the same calculation as E1's private `cast_face`. -/
theorem cast_rusanov (x y : ℚ) :
    ((Scalar.rusanov x y : ℚ) : ℝ) = Scalar.rusanov (x : ℝ) (y : ℝ) := by
  simp [Scalar.rusanov, Scalar.burgersFlux, cast_abs, cast_max, cast_two]

end CFDLean.Exec.E1.E1M
