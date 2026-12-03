import FloatLib.Floats.Formats.IEEE754.Native.Model.Representation

/-! Route for `−` (FP-1 proposal): core `Float` subtraction is addition of the negation, for every input.
Uses only Lean's core float model and FloatLib's public packing lemmas
(`unpack_pack_unpack`, `unpackSign_packComponents` and friends), not FloatLib's subtraction closure. -/

namespace CFDLeanFP.Binary64

open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat
open FloatLib.Floats.Formats.BinaryInterchange.Model

theorem sign_apply_neg (s : Sign) (n : Int) : (-s).apply n = -(s.apply n) := by
  cases s with
  | negative => exact (Int.neg_neg n).symm
  | positive => rfl

theorem sign_neg_neg (s : Sign) : -(-s) = s := by cases s <;> rfl

/-- The unpacked model: `sub spec a b = add spec a b.neg`, for every input. -/
theorem unpacked_sub_eq_add_neg (spec : Format) (a b : UnpackedFloat) :
    UnpackedFloat.sub spec a b = UnpackedFloat.add spec a b.neg := by
  cases a <;> cases b <;>
    simp only [UnpackedFloat.sub, UnpackedFloat.add, UnpackedFloat.neg, sign_apply_neg, Int.sub_eq_add_neg]

theorem unpack_packComponents_neg (spec : Format) (sign : Sign)
    (exponent : BitVec spec.exponentBits)
    (mantissa : BitVec spec.mantissaBitsWithoutImplicit) :
    unpack spec (packComponents spec (-sign) exponent mantissa) =
      UnpackedFloat.neg (unpack spec (packComponents spec sign exponent mantissa)) := by
  have hs (s : Sign) : Sign.ofBitVec s.toBitVec = s := by cases s <;> rfl
  simp only [UnpackedFloat.unpack,
    unpackExponent_packComponents, unpackMantissa_packComponents,
    unpackSign_packComponents, hs]
  split <;> split <;> (try split) <;> rfl

theorem unpack_pack_neg (spec : Format) (value : UnpackedFloat) :
    unpack spec (pack spec value.neg) = UnpackedFloat.neg (unpack spec (pack spec value)) := by
  cases value with
  | notANumber => simp [UnpackedFloat.neg]
  | infinity sign => exact unpack_packComponents_neg spec sign _ _
  | zero sign => exact unpack_packComponents_neg spec sign _ _
  | finite sign mantissa exponent hm =>
      change unpack spec (pack spec (.finite (-sign) mantissa exponent hm)) = _
      simp only [UnpackedFloat.pack]
      split <;> (try split) <;> simp only [packedInfinity, unpack_packComponents_neg]

/-- Core `Float`: `x - y = x + -y`, for every input. -/
theorem float_sub_eq_add_neg (x y : Float) : x - y = x + -y := by
  show Float.ofModel (x.toModel - y.toModel) = Float.ofModel (x.toModel + (-y.toModel))
  congr 1
  show Float.Model.pack (UnpackedFloat.sub Format.binary64 x.toModel.unpack y.toModel.unpack) =
    Float.Model.pack (UnpackedFloat.add Format.binary64 x.toModel.unpack
      (Float.Model.unpack (Float.Model.pack y.toModel.unpack.neg)))
  have h : Float.Model.unpack (Float.Model.pack y.toModel.unpack.neg) = y.toModel.unpack.neg := by
    show unpack Format.binary64 (UInt64.ofBitVec (pack Format.binary64 _)).toBitVec = _
    rw [unpack_pack_neg]
    exact congrArg UnpackedFloat.neg (unpack_pack_unpack _ _)
  rw [h, unpacked_sub_eq_add_neg]

end CFDLeanFP.Binary64
