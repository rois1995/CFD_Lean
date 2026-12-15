import CFDLean.Verification.MD64Challenge

namespace CFDLean.Verification.MD64Verify

open MD64Challenge

theorem cartesian_quadratic_change : CartesianQuadraticChange := @CFDLean.Scalar.FiniteVolume.ClosedMesh.candidate_entropy_change

theorem cartesian_burgers_ssprk : CartesianBurgersSsprk := @CFDLean.Exec.FV.Contracts.Entropy.Cartesian.checkedSSPRK3_sound

theorem burgers_muscl_row_reduction : BurgersMusclRowReduction := @CFDLean.Exec.FV.Contracts.Entropy.Cartesian.firstOrMuscl_repeatRow_advance

theorem burgers_weno_row_reduction : BurgersWenoRowReduction := @CFDLean.Exec.FV.Contracts.Entropy.Cartesian.weno_repeatRow_advance

theorem burgers_native_prefixes : BurgersNativePrefixes := @CFDLean.Exec.FV.Contracts.Multidimensional.certifyBurgersPrefixes_sound

theorem euler_line_used_traces : EulerLineUsedTraces := @CFDLean.Exec.FV.Contracts.Multidimensional.intervalEulerLineForward_sound

theorem euler_line_native_slots : EulerLineNativeSlots := @CFDLean.Exec.FV.Contracts.Multidimensional.certifyEulerLineStep_sound

theorem euler_line_native_prefixes : EulerLineNativePrefixes := @CFDLean.Exec.FV.Contracts.Multidimensional.certifyEulerLinePrefixes_sound

theorem euler_cartesian_used_traces : EulerCartesianUsedTraces := @CFDLean.Exec.FV.Contracts.Multidimensional.intervalEulerCartesianForward_sound

theorem euler_cartesian_native_slots : EulerCartesianNativeSlots := @CFDLean.Exec.FV.Contracts.Multidimensional.certifyEulerCartesianStep_sound

theorem euler_cartesian_native_prefixes : EulerCartesianNativePrefixes := @CFDLean.Exec.FV.Contracts.Multidimensional.certifyEulerCartesianPrefixes_sound

theorem physical_entropy_convex : PhysicalEntropyConvex := @CFDLean.Exec.FV.Contracts.Multidimensional.physicalEulerEntropy_convex

theorem physical_line_entropy_convex : PhysicalLineEntropyConvex := @CFDLean.Exec.FV.Contracts.Multidimensional.physicalEulerLineEntropy_convex

theorem physical_contact_positive : PhysicalContactPositive := @CFDLean.Exec.FV.Contracts.Multidimensional.eulerContact_faceEntropy

theorem physical_contact_strict : PhysicalContactStrict := @CFDLean.Exec.FV.Contracts.Multidimensional.eulerContact_strict_entropy

theorem line_entropy_local : LineEntropyLocal := @CFDLean.Exec.FV.Contracts.Multidimensional.eulerLineFieldSSP_localEntropy

theorem line_entropy_global : LineEntropyGlobal := @CFDLean.Exec.FV.Contracts.Multidimensional.eulerLineFieldSSP_globalEntropy

theorem line_entropy_conservation : LineEntropyConservation := @CFDLean.Exec.FV.Contracts.Multidimensional.eulerLineFieldSSP_conserved

theorem cartesian_entropy_local : CartesianEntropyLocal := @CFDLean.Exec.FV.Contracts.Multidimensional.exactEulerCartesianSSP_localEntropy

theorem cartesian_entropy_global : CartesianEntropyGlobal := @CFDLean.Exec.FV.Contracts.Multidimensional.exactEulerCartesianSSP_globalEntropy

theorem cartesian_entropy_conservation : CartesianEntropyConservation := @CFDLean.Exec.FV.Contracts.Multidimensional.exactEulerCartesianSSP_conserved

theorem certified_slot_budgets : CertifiedSlotBudgets := @CFDLean.Exec.FV.Contracts.Multidimensional.certifySlot_sound

theorem certified_stage_cfl : CertifiedStageCfl := @CFDLean.Exec.FV.Contracts.Multidimensional.cflChecks_sound

theorem certified_thermodynamic_choice : CertifiedThermodynamicChoice := @CFDLean.Exec.FV.Contracts.Multidimensional.thermodynamicBranch_sound

theorem certified_thermodynamic_margins : CertifiedThermodynamicMargins := @CFDLean.Exec.FV.Contracts.Multidimensional.checkThermodynamicMargins_sound

end CFDLean.Verification.MD64Verify
