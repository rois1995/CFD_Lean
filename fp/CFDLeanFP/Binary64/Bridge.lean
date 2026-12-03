import CFDLeanFP.Binary64.Constants
import CFDLeanFP.Binary64.Decode
import FloatLib.Floats.Formats.IEEE754.Native.AddSub
import FloatLib.Floats.Formats.IEEE754.Native.MulDiv

/-! Internal steps shared by FP-1b and FP-1c: finiteness of decoded operands and the import of core `+ × ÷` as
FloatLib model operations (FloatLib `7835e85c`, `IEEE754/Native/AddSub.lean:242`, `MulDiv.lean:574`, `:583`).
Nothing here is part of the downstream interface. -/
namespace CFDLeanFP.Binary64

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.ExecFloat

/-- The binary64 model of a core `Float`. -/
noncomputable abbrev M (x : Float) : Model FloatFormat.binary64 :=
  Binary.toModel (Binary.ofFloat x : FloatLib.Floats.Binary64)

theorem isFinite_of_value {x : Float} {a : ℚ} (h : CFDLean.Exec.E1.value x = some a) : x.isFinite = true := by
  rw [← CFDLean.Exec.E1.value_isSome, h]; rfl

theorem model_isFinite {x : Float} {a : ℚ} (h : CFDLean.Exec.E1.value x = some a) :
    Model.isFinite (M x) = true :=
  isFinite_ofFloat_of_value h

theorem cast_M {x : Float} {a : ℚ} (h : CFDLean.Exec.E1.value x = some a) : (a : ℝ) = Model.toReal (M x) :=
  cast_value_eq_toReal h

theorem model_isFinite_iff (x : Float) : Model.isFinite (M x) = x.isFinite :=
  Binary.isFinite_ofFloat x

theorem model_add {x y : Float} (hx : x.isFinite = true) (hy : y.isFinite = true) :
    M (x + y) = Model.add (M x) (M y) := by
  show Binary.toModel (Binary.ofFloat (x + y) : FloatLib.Floats.Binary64) = _
  rw [Binary.ofFloat_add_of_isFinite x y hx hy]
  simp only [Binary.toModel_hAdd]
  rfl

theorem model_mul {x y : Float} (hx : x.isFinite = true) (hy : y.isFinite = true) :
    M (x * y) = Model.mul (M x) (M y) := by
  show Binary.toModel (Binary.ofFloat (x * y) : FloatLib.Floats.Binary64) = _
  rw [Binary.ofFloat_mul_of_isFinite x y hx hy]
  simp only [Binary.toModel_hMul]
  rfl

theorem model_div {x y : Float} (hx : x.isFinite = true) (hy : y.isFinite = true) :
    M (x / y) = Model.div (M x) (M y) := by
  show Binary.toModel (Binary.ofFloat (x / y) : FloatLib.Floats.Binary64) = _
  rw [Binary.ofFloat_div_of_isFinite x y hx hy]
  simp only [Binary.toModel_hDiv]
  rfl

theorem isZero_eq_false {y : Float} {b : ℚ} (hy : CFDLean.Exec.E1.value y = some b) (hb : b ≠ 0) :
    Model.isZero (M y) = false := by
  cases h : Model.isZero (M y)
  · rfl
  · have h0 := Model.toReal_eq_zero_of_isZero (M y) h
    rw [← cast_M hy] at h0
    exact absurd (by exact_mod_cast h0) hb

end CFDLeanFP.Binary64
