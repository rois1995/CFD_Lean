import CFDLean.Exec.E1.Binary64
import FloatLib.Floats.Formats.IEEE754.Native.Roundoff
import FloatLib.Floats.Formats.BinaryInterchange.Model.RealSemantics

/-! FP-1a: the accepted E1 decoder agrees with FloatLib's binary64 real value (FloatLib `7835e85c`).
This is the only FP-1 module whose statements mention FloatLib definitions; it is the bridge. -/
namespace CFDLeanFP.Binary64

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.ExecFloat

/-- A public restatement of the body of `E1.value`, whose helper `unpackedValue` is private. Proved by unfolding,
so the accepted E1 module needs no change. -/
theorem value_eq_match (x : Float) :
    CFDLean.Exec.E1.value x =
      match x.toModel.unpack with
      | .zero _ => some 0
      | .finite sign mantissa exponent _ =>
        some (match sign with
          | .positive => (mantissa : Rat) * (2 : Rat) ^ exponent
          | .negative => -((mantissa : Rat) * (2 : Rat) ^ exponent))
      | .infinity _ | .notANumber => none := by
  unfold CFDLean.Exec.E1.value
  cases x.toModel.unpack <;> rfl

/-- The decoded rational of a finite value, cast to `ℝ`, is FloatLib's real value of its import. -/
theorem cast_value_eq_toReal {x : Float} {a : ℚ} (h : CFDLean.Exec.E1.value x = some a) :
    (a : ℝ) = Model.toReal (Binary.toModel (Binary.ofFloat x : FloatLib.Floats.Binary64)) := by
  rw [value_eq_match] at h
  change (a : ℝ) = Model.toReal (Model.ofFloatModel x.toModel)
  rw [Model.toReal_eq_unpackedToReal_toModel (by decide)]
  change (a : ℝ) = Model.unpackedToReal x.toModel.unpack
  generalize x.toModel.unpack = v at h ⊢
  cases v with
  | zero s =>
    cases h
    simp
  | finite s m e hm =>
    cases s <;> cases h <;>
      simp [Model.modelSignBit, FloatLib.Floats.Formats.Flocq.bpow, FloatLib.Numerics.binaryRadix,
        FloatLib.Numerics.Radix.toReal]
  | infinity s => cases h
  | notANumber => cases h

/-- **FP-1a** (decoder agreement). A finite core `Float` decodes by `E1.value` to a rational whose cast to `ℝ` is
FloatLib's real value of the binary64 import. -/
theorem value_toReal_ofFloat (x : Float) (hx : x.isFinite = true) :
    ∃ a : ℚ, CFDLean.Exec.E1.value x = some a ∧
      (a : ℝ) = Model.toReal (Binary.toModel (Binary.ofFloat x : FloatLib.Floats.Binary64)) := by
  have hs := CFDLean.Exec.E1.value_isSome x
  rw [hx] at hs
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨a, ha, cast_value_eq_toReal ha⟩

/-- A finite decoded value has a finite binary64 import. -/
theorem isFinite_ofFloat_of_value {x : Float} {a : ℚ} (h : CFDLean.Exec.E1.value x = some a) :
    Binary.isFinite (Binary.ofFloat x : FloatLib.Floats.Binary64) = true := by
  rw [Binary.isFinite_ofFloat, ← CFDLean.Exec.E1.value_isSome, h]
  rfl

end CFDLeanFP.Binary64
