import CFDLeanFP

/-! FP-1 axiom audit: `#print axioms` of every FP-1 declaration and of every FloatLib declaration FP-1 composes
(FloatLib `7835e85c`), and of the accepted E1 decoder lemma. CI runs `lake env lean Audit.lean` and fails on any
axiom outside `propext`, `Classical.choice` and `Quot.sound` (`check_audit.py`). -/

-- accepted E1 decoder
#print axioms CFDLean.Exec.E1.value_isSome

-- CFDLeanFP/Binary64/Constants.lean
#print axioms CFDLeanFP.Binary64.u
#print axioms CFDLeanFP.Binary64.eta
#print axioms CFDLeanFP.Binary64.maxFinite
#print axioms CFDLeanFP.Binary64.u_pos
#print axioms CFDLeanFP.Binary64.eta_pos
#print axioms CFDLeanFP.Binary64.cast_u
#print axioms CFDLeanFP.Binary64.cast_eta
#print axioms CFDLeanFP.Binary64.cast_maxFinite

-- CFDLeanFP/Binary64/Decode.lean
#print axioms CFDLeanFP.Binary64.value_eq_match
#print axioms CFDLeanFP.Binary64.cast_value_eq_toReal
#print axioms CFDLeanFP.Binary64.value_toReal_ofFloat
#print axioms CFDLeanFP.Binary64.isFinite_ofFloat_of_value

-- CFDLeanFP/Binary64/SubAsAddNeg.lean
#print axioms CFDLeanFP.Binary64.sign_apply_neg
#print axioms CFDLeanFP.Binary64.sign_neg_neg
#print axioms CFDLeanFP.Binary64.unpacked_sub_eq_add_neg
#print axioms CFDLeanFP.Binary64.unpack_packComponents_neg
#print axioms CFDLeanFP.Binary64.unpack_pack_neg
#print axioms CFDLeanFP.Binary64.float_sub_eq_add_neg

-- CFDLeanFP/Binary64/Bridge.lean
#print axioms CFDLeanFP.Binary64.M
#print axioms CFDLeanFP.Binary64.isFinite_of_value
#print axioms CFDLeanFP.Binary64.model_isFinite
#print axioms CFDLeanFP.Binary64.cast_M
#print axioms CFDLeanFP.Binary64.model_isFinite_iff
#print axioms CFDLeanFP.Binary64.model_add
#print axioms CFDLeanFP.Binary64.model_mul
#print axioms CFDLeanFP.Binary64.model_div
#print axioms CFDLeanFP.Binary64.isZero_eq_false

-- CFDLeanFP/Binary64/Exact.lean
#print axioms CFDLeanFP.Binary64.unpackedRat
#print axioms CFDLeanFP.Binary64.value_eq_unpackedRat
#print axioms CFDLeanFP.Binary64.Canon
#print axioms CFDLeanFP.Binary64.canon_of_unpack
#print axioms CFDLeanFP.Binary64.lt_of_exp_lt
#print axioms CFDLeanFP.Binary64.then_eq_compare
#print axioms CFDLeanFP.Binary64.isLE_compare
#print axioms CFDLeanFP.Binary64.isLE_swap_compare
#print axioms CFDLeanFP.Binary64.mag_pos
#print axioms CFDLeanFP.Binary64.unpack_le_iff
#print axioms CFDLeanFP.Binary64.unpack_neg
#print axioms CFDLeanFP.Binary64.unpack_abs
#print axioms CFDLeanFP.Binary64.value_neg
#print axioms CFDLeanFP.Binary64.value_abs
#print axioms CFDLeanFP.Binary64.le_iff
#print axioms CFDLeanFP.Binary64.value_max
#print axioms CFDLeanFP.Binary64.value_two
#print axioms CFDLeanFP.Binary64.value_neg_real
#print axioms CFDLeanFP.Binary64.value_abs_real
#print axioms CFDLeanFP.Binary64.le_iff_real
#print axioms CFDLeanFP.Binary64.value_max_real
#print axioms CFDLeanFP.Binary64.value_two_real

-- CFDLeanFP/Binary64/StandardModel.lean
#print axioms CFDLeanFP.Binary64.add_error
#print axioms CFDLeanFP.Binary64.sub_error
#print axioms CFDLeanFP.Binary64.mul_error
#print axioms CFDLeanFP.Binary64.div_error
#print axioms CFDLeanFP.Binary64.add_error_real
#print axioms CFDLeanFP.Binary64.sub_error_real
#print axioms CFDLeanFP.Binary64.mul_error_real
#print axioms CFDLeanFP.Binary64.div_error_real

-- CFDLeanFP/Binary64/Overflow.lean
#print axioms CFDLeanFP.Binary64.add_isFinite
#print axioms CFDLeanFP.Binary64.sub_isFinite
#print axioms CFDLeanFP.Binary64.mul_isFinite
#print axioms CFDLeanFP.Binary64.div_isFinite
#print axioms CFDLeanFP.Binary64.add_isFinite_real
#print axioms CFDLeanFP.Binary64.sub_isFinite_real
#print axioms CFDLeanFP.Binary64.mul_isFinite_real
#print axioms CFDLeanFP.Binary64.div_isFinite_real

-- CFDLeanFP/Binary64/Controls.lean
#print axioms CFDLeanFP.Binary64.c1_point_one_add_point_two
#print axioms CFDLeanFP.Binary64.c2_subnormal_add_exact
#print axioms CFDLeanFP.Binary64.c3_subnormal_mul
#print axioms CFDLeanFP.Binary64.c4_subnormal_div
#print axioms CFDLeanFP.Binary64.c5_overflow_add
#print axioms CFDLeanFP.Binary64.c6_two
#print axioms CFDLeanFP.Binary64.c7_max_signed_zero
#print axioms CFDLeanFP.Binary64.c8_max_distinct
#print axioms CFDLeanFP.Binary64.c3_operands
#print axioms CFDLeanFP.Binary64.c3_half
#print axioms CFDLeanFP.Binary64.c4_two
#print axioms CFDLeanFP.Binary64.c5_operand
#print axioms CFDLeanFP.Binary64.zpow_1074
#print axioms CFDLeanFP.Binary64.zpow_1073
#print axioms CFDLeanFP.Binary64.eta_eq
#print axioms CFDLeanFP.Binary64.u_mul_lt
#print axioms CFDLeanFP.Binary64.c3_mul_error_instance
#print axioms CFDLeanFP.Binary64.c4_div_error_instance
#print axioms CFDLeanFP.Binary64.c5_add_isFinite_instance

-- FloatLib, FP-1a
#print axioms FloatLib.Floats.ExecFloat.Binary.toModel_ofFloat
#print axioms FloatLib.Floats.ExecFloat.Binary.isFinite_ofFloat
#print axioms FloatLib.Floats.Formats.BinaryInterchange.Model.toModel_ofFloatModel
#print axioms FloatLib.Floats.Formats.BinaryInterchange.Model.toReal_eq_unpackedToReal_toModel
#print axioms FloatLib.Floats.Formats.BinaryInterchange.Model.unpackedToReal_zero
#print axioms FloatLib.Floats.Formats.BinaryInterchange.Model.unpackedToReal_finite

-- FloatLib, FP-1b
#print axioms FloatLib.Floats.ExecFloat.Binary.ofFloat_add_of_isFinite
#print axioms FloatLib.Floats.ExecFloat.Binary.ofFloat_mul_of_isFinite
#print axioms FloatLib.Floats.ExecFloat.Binary.ofFloat_div_of_isFinite
#print axioms FloatLib.Floats.ExecFloat.Binary.toModel_hAdd
#print axioms FloatLib.Floats.ExecFloat.Binary.toModel_hMul
#print axioms FloatLib.Floats.ExecFloat.Binary.toModel_hDiv
#print axioms FloatLib.Floats.Formats.BinaryInterchange.Model.abs_toReal_add_sub_le_unitRoundoffAt
#print axioms FloatLib.Floats.Formats.BinaryInterchange.Model.toReal_mul_eq_roundAt
#print axioms FloatLib.Floats.Formats.BinaryInterchange.Model.toReal_div_eq_roundAt
#print axioms FloatLib.Floats.Formats.BinaryInterchange.Model.abs_roundAt_sub_le_unitRoundoffAt

-- FloatLib, constants
#print axioms FloatLib.Floats.Formats.BinaryInterchange.Model.unitRoundoffAt_eq
#print axioms FloatLib.Floats.Formats.BinaryInterchange.Model.underflowErrorAt_eq
#print axioms FloatLib.Floats.Formats.BinaryInterchange.Model.toReal_posMaxFinite_ieee

-- FloatLib, FP-1c
#print axioms FloatLib.Floats.Formats.BinaryInterchange.Model.isFinite_add_of_abs_toReal_add_le_posMaxFinite
#print axioms FloatLib.Floats.Formats.BinaryInterchange.Model.isFinite_mul_of_abs_mul_le_posMaxFinite
#print axioms FloatLib.Floats.Formats.BinaryInterchange.Model.isFinite_div_of_abs_div_le_posMaxFinite
#print axioms FloatLib.Floats.Formats.BinaryInterchange.Model.toReal_eq_zero_of_isZero

-- FloatLib, route for -
#print axioms FloatLib.Floats.Formats.BinaryInterchange.Model.unpack_pack_unpack
#print axioms FloatLib.Floats.Formats.BinaryInterchange.Model.unpack_pack_notANumber
#print axioms FloatLib.Floats.Formats.BinaryInterchange.Model.unpackSign_packComponents

-- Lean core, route for -
#print axioms Float.Model.UnpackedFloat.unpackExponent_packComponents
#print axioms Float.Model.UnpackedFloat.unpackMantissa_packComponents

-- FP2-LOCAL theorem types and transitive axiom dependencies
#check @CFDLeanFP.BurgersFE.local_words
#print axioms CFDLeanFP.BurgersFE.local_words
#check @CFDLeanFP.BurgersFE.local_finite
#print axioms CFDLeanFP.BurgersFE.local_finite
#check @CFDLeanFP.BurgersFE.local_defect
#print axioms CFDLeanFP.BurgersFE.local_defect

-- C3 replacement statements over the shared kernel
#check @CFDLeanFP.BurgersFE.shared_fe_reference
#print axioms CFDLeanFP.BurgersFE.shared_fe_reference
#check @CFDLeanFP.BurgersFE.shared_local_words
#print axioms CFDLeanFP.BurgersFE.shared_local_words
#check @CFDLeanFP.BurgersFE.shared_local_finite
#print axioms CFDLeanFP.BurgersFE.shared_local_finite
#check @CFDLeanFP.BurgersFE.shared_local_defect
#print axioms CFDLeanFP.BurgersFE.shared_local_defect

-- FP2-TRAJ prefix theorem and its transitive axiom dependencies
#check @CFDLeanFP.BurgersFE.trajectory_prefix
#print axioms CFDLeanFP.BurgersFE.trajectory_prefix

-- FP2-RUN, pure checker with an explicit driver capture premise
#check @CFDLeanFP.BurgersFE.manifest_sound
#print axioms CFDLeanFP.BurgersFE.manifest_sound

#print axioms CFDLeanFP.BurgersFE.blend_cell_finite
#print axioms CFDLeanFP.BurgersFE.step_bound
#print axioms CFDLeanFP.BurgersFE.ssprk3_trajectory_prefix

-- FP3-RUN, serialized prefix bounds with the explicit driver capture premise
#check @CFDLeanFP.BurgersFE.ssprk3_manifest_sound
#print axioms CFDLeanFP.BurgersFE.ssprk3_manifest_sound
