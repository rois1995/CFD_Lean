import Mathlib.Data.Rat.Cast.Order
import Mathlib.Basic.Real.Basic

namespace CFDLean.Exec.RestartRadius

/-- Add an outward local-defect bound to the transported radius. -/
@[inline] def advance (transported defect : ℚ) : ℚ := transported + defect

/-- The transition supplies the stability inequality on its qualified domain. -/
theorem advance_sound {X : Type*} (distance : X → X → ℝ)
    (triangle : ∀ a b c, distance a c ≤ distance a b + distance b c)
    (exactNext centerImage nextCenter : X)
    {previousDistance qualifiedDistance : ℝ} {r B L δ transported defect : ℚ}
    (initial : previousDistance ≤ (r : ℝ))
    (conversionNonneg : 0 ≤ B) (stabilityNonneg : 0 ≤ L)
    (conversion : qualifiedDistance ≤ (B : ℝ) * previousDistance)
    (stability : distance exactNext centerImage ≤ (L : ℝ) * qualifiedDistance)
    (localBound : distance centerImage nextCenter ≤ (δ : ℝ))
    (transportRound : L * B * r ≤ transported) (defectRound : δ ≤ defect) :
    distance exactNext nextCenter ≤ (advance transported defect : ℝ) := by
  have b : 0 ≤ (B : ℝ) := Rat.cast_nonneg.mpr conversionNonneg
  have l : 0 ≤ (L : ℝ) := Rat.cast_nonneg.mpr stabilityNonneg
  have trans : (L : ℝ) * ((B : ℝ) * (r : ℝ)) ≤ (transported : ℝ) := by
    simpa only [Rat.cast_mul, mul_assoc] using
      (Rat.cast_le.mpr transportRound : ((L * B * r : ℚ) : ℝ) ≤ (transported : ℝ))
  have bound := stability.trans
    ((mul_le_mul_of_nonneg_left (conversion.trans (mul_le_mul_of_nonneg_left initial b)) l).trans trans)
  simpa only [advance, Rat.cast_add] using
    (triangle exactNext centerImage nextCenter).trans
      (add_le_add bound (localBound.trans (Rat.cast_le.mpr defectRound)))

end CFDLean.Exec.RestartRadius
