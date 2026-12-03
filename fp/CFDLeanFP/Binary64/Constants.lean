import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Finiteness

/-! FP-1 binary64 constants, stated over `ℚ`, and their FloatLib identities (FloatLib `7835e85c`).
The identities are internal: the downstream interface uses only the rational constants. -/
namespace CFDLeanFP.Binary64

open FloatLib.Floats.Formats.BinaryInterchange

/-- Unit roundoff of binary64, round to nearest: `2^-53`. -/
def u : ℚ := 1 / 2 ^ 53

/-- Underflow allowance: half the least subnormal, `2^-1075`. -/
def eta : ℚ := 1 / 2 ^ 1075

/-- The largest finite binary64 value `(2^53 − 1)·2^971` (word `0x7FEFFFFFFFFFFFFF`). -/
def maxFinite : ℚ := (2 ^ 53 - 1) * 2 ^ 971

theorem u_pos : 0 < u := by unfold u; positivity
theorem eta_pos : 0 < eta := by unfold eta; positivity

theorem cast_u : ((u : ℚ) : ℝ) = Model.unitRoundoffAt FloatFormat.binary64 := by
  rw [Model.unitRoundoffAt_eq]
  norm_num [u, FloatFormat.binary64]

theorem cast_eta : ((eta : ℚ) : ℝ) = Model.underflowErrorAt FloatFormat.binary64 := by
  rw [Model.underflowErrorAt_eq]
  norm_num [eta, FloatFormat.binary64, FloatFormat.minSubnormalExponent, FloatFormat.minNormalExponent]

theorem cast_maxFinite :
    ((maxFinite : ℚ) : ℝ) = Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
  rw [Model.toReal_posMaxFinite_ieee _ (by decide)]
  norm_num [maxFinite, FloatFormat.binary64, FloatFormat.ieeeMaxNormalExponent, FloatFormat.bias, Model.pow2,
    Model.bpow, FloatLib.Floats.Formats.Flocq.bpow, FloatLib.Numerics.binaryRadix, FloatLib.Numerics.Radix.toReal,
    Nat.shiftLeft_eq]

end CFDLeanFP.Binary64
