import Lean
import FV2Main
import FV1DUnifiedDriver
import CFDLean.Exec.FV.Contracts.IndexedBalance
import CFDLean.Exec.FV.Indexed2DRefinement
import CFDLean.Exec.FV.Periodic2DAdvectionRate
import CFDLean.Exec.E1.EulerIntervalTrajectory
import CFDLean.Exec.E1.SharedStep
import CFDLean.Exec.E1.SharedPropagation
import CFDLean.Exec.E1.SharedSSPRK3
import CFDLean.Exec.E1.SharedLimiter
import CFDLean.Exec.E1.SharedIntervalLimiter
import CFDLean.Exec.E1.RestartSoundness
import CFDLean.Exec.E1.ShadowBurgers
import CFDLean.Exec.UnifiedBurgersRefinement
import CFDLean.Exec.FV.Contracts.Burgers
import CFDLean.Exec.FV.Contracts.DyadicEvidence
import CFDLean.Verification.ContractsBurgersUniform
import CFDLean.Verification.BurgersE0SharedVerify
import CFDLean.Exec.FV.Contracts.ShadowEvidence

open Lean Elab Command

open CFDLean.Exec in
example {α : Type} [Scalar α] :
    (FV.Instances.burgers : FV.Model α α α) =
      let legacy : FV1D.Model α α := FV1D.burgers
      { zero := 0
        add := legacy.add
        sub := legacy.sub
        scale := legacy.scale
        flux := fun area u => area * legacy.flux u
        speed := fun area l r => Scalar.abs area * legacy.speed l r
        admissible := fun _ => True
        testAdmissible := fun _ => true } := rfl

open CFDLean.Exec in
example {α : Type} [Scalar α] :
    FV.Periodic2D.burgersModel (α := α) = FV.Instances.burgersDiagonal ∧
      FV.Periodic2D.burgersTransfer (α := α) = FV.Instances.burgersDiagonalTransfer :=
  ⟨rfl, rfl⟩

open CFDLean.Exec in
example {α : Type} [Scalar α] :
    (FV1D.Compatibility.legacyBurgers : FV.Model α α α) =
      FV1D.Compatibility.unitModel FV1D.burgers 0 (fun _ => true) := rfl

open CFDLean.Exec FV1D.Compatibility in
/-- Each observed stage uses the public shared spatial operator. -/
example (m : E1.Interval.Method) (dx dt : Float) (u : Array Float) :
    E1.Restart.nativeStages m dx dt u = match m with
      | .forwardEuler => #[uniformBurgersFirstOrder dx dt u]
      | .ssprk3 => (FV.ssprk3Slots (0 : Float) (uniformBurgersFirstOrder dx dt) axpby u).toArray := by
  cases m <;> rfl

open CFDLean.Exec FV1D.Compatibility in
/-- The shared FE update agrees with the exact archived modulo-index expression for every scalar. -/
example {α : Type} [Scalar α] (dx dt : α) (u : Array α) :
    uniformBurgersFirstOrder dx dt u = Array.ofFn (fun i : Fin u.size =>
      u[i] + dt * (-(Scalar.rusanov u[i] (u[(i.val + 1) % u.size]'(succ_mod_lt i)) -
        Scalar.rusanov (u[(i.val + u.size - 1) % u.size]'(pred_mod_lt i)) u[i]) / dx)) := by
  apply Array.ext (by simp)
  intro j hj _
  have within : j < u.size := by simpa using hj
  have cell := uniformBurgersFirstOrder_apply dx dt u ⟨j, within⟩
  change (uniformBurgersFirstOrder dx dt u)[j]'hj = _ at cell
  rw [cell]
  simp only [Array.getElem_ofFn, nextIdx, prevIdx, Fin.getElem_fin]

open CFDLean.Exec FV1D.Compatibility in
/-- The autonomous schedules agree with the archived stage expressions and operand order. -/
example {α : Type} [Scalar α] (dx dt : α) (u : Array α) :
    let fe := uniformBurgersFirstOrder dx dt
    uniformBurgersSchedule .ssprk2 dx dt u = axpby Scalar.half u Scalar.half (fe (fe u)) ∧
    uniformBurgersSchedule .ssprk3 dx dt u =
      axpby Scalar.third u Scalar.twoThirds (fe (axpby Scalar.threeQuarters u Scalar.quarter (fe (fe u)))) :=
  ⟨rfl, rfl⟩

run_cmd do
  let env ← getEnv
  for profile in [`CFDLean.Exec.FV.Internal.ArithmeticProfile.fixedEuler2D,
      `CFDLean.Exec.FV.Internal.ArithmeticProfile.periodicAdvection2D,
      `CFDLean.Exec.FV.Internal.ArithmeticProfile.periodicBurgers2D,
      `CFDLean.Exec.FV.Internal.rusanovScalar2DProfile,
      `CFDLean.Exec.FV.Contracts.burgersTransfer_eq_dispatch] do
    if env.contains profile then
      throwError "Retired arithmetic profile or binding remains in the active package: {profile}"

run_cmd do
  let env ← getEnv
  for entryPoint in [`CFDLean.Exec.Mesh2D.PeriodicMUSCL.forwardEuler,
      `CFDLean.Exec.Mesh2D.PeriodicMUSCL.blend,
      `CFDLean.Exec.Mesh2D.PeriodicBurgers.forwardEuler,
      `CFDLean.Exec.Mesh2D.PeriodicBurgers.forwardEulerWith,
      `CFDLean.Exec.Mesh2D.PeriodicMUSCL.ssprk2,
      `CFDLean.Exec.Mesh2D.PeriodicMUSCL.ssprk3,
      `CFDLean.Exec.Mesh2D.PeriodicBurgers.ssprk2,
      `CFDLean.Exec.Mesh2D.PeriodicBurgers.ssprk3,
      `CFDLean.Exec.Mesh2D.PeriodicBurgers.ssprk2With,
      `CFDLean.Exec.Mesh2D.PeriodicBurgers.ssprk3With] do
    if env.contains entryPoint then
      throwError "Retired periodic stage entry point remains in the active package: {entryPoint}"

private def requireIndependent (label : String) (roots : List Name)
    (retired : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut pending := roots
  let mut seen : NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    let userName := (privateToUserName? name).getD name
    if retired.any (·.isPrefixOf userName) then
      throwError "{label} depends on legacy declaration {name}"
    seen := seen.insert name
    let some info := env.find? name | throwError "Unknown declaration {name}"
    pending := info.getUsedConstantsAsSet.toList ++ pending
    if let .recInfo recursor := info then
      pending := recursor.rules.flatMap (fun rule => rule.rhs.getUsedConstants.toList) ++ pending
    pending := (Compiler.getImplementedBy? env name).toList ++ pending
    let recursive := Compiler.mkUnsafeRecName name
    if env.contains recursive then
      pending := recursive :: pending
    let csimp ← liftCoreM <| Compiler.CSimp.replaceConstant? env
      (mkConst name (info.levelParams.map Level.param))
    pending := (csimp.map Expr.constName!).toList ++ pending
  logInfo m!"{label} closure passed for {seen.toList.length} declarations"

private def retiredPeriodicResiduals : List Name :=
  [`CFDLean.Exec.Mesh2D.PeriodicBurgers.scatterInterior,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.residual,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.residual]

run_cmd do
  let env ← getEnv
  for name in [`CFDLean.Exec.Mesh2D.PeriodicBurgers.scatterInterior.eq_1,
      `CFDLean.Exec.Mesh2D.PeriodicMUSCL.residual.eq_1] do
    if env.contains name then
      throwError "Retired periodic residual equation {name} in the active package"
  let leftover := env.constants.fold (fun found name _ =>
    let userName := (privateToUserName? name).getD name
    if retiredPeriodicResiduals.any (·.isPrefixOf userName) then some name else found)
    (none : Option Name)
  if let some name := leftover then
    throwError "Retired periodic residual declaration {name} in the active package"
  requireIndependent "Periodic driver, shared residual and real refinements" [
    `FV2Driver.burgersPhysics,
    `FV2Driver.physics,
    `FV2Driver.periodicPhysics,
    mkPrivateNameCore `FV2Main `periodicRun,
    `CFDLean.Exec.FV.Periodic2D.step,
    `CFDLean.Exec.FV.Periodic2D.burgersRadius,
    `CFDLean.Exec.FV.Periodic2D.advance_eqGeneric,
    `CFDLean.Exec.FV.Periodic2D.advectionForwardEuler_refines,
    `CFDLean.Exec.FV.Periodic2D.burgersForwardEuler_refines,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.residualWith_zero,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.residual_refine,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.residual_refine] retiredPeriodicResiduals

private def retiredPeriodicRates : List Name :=
  [`CFDLean.Exec.Mesh2D.PeriodicBurgers.stageDissipations,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.localRates,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.speed,
    `CFDLean.Exec.FV.Reconstruction2D.stageDissipations_eqGeneric,
    `CFDLean.Exec.FV.Periodic2D.burgersRadius_eq_legacy,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.localRates_eqGeneric,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.speed_eqGeneric,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.faceRate_eqStageDissipations]

run_cmd do
  let env ← getEnv
  let leftover := env.constants.fold (fun found name _ =>
    let userName := (privateToUserName? name).getD name
    if retiredPeriodicRates.any (·.isPrefixOf userName) then some name else found)
    (none : Option Name)
  if let some name := leftover then
    throwError "Retired periodic CFL declaration {name} in the active package"
  requireIndependent "Periodic driver, shared CFL rate and advection refinements" [
    `FV2Driver.burgersPhysics,
    `FV2Driver.physics,
    `FV2Driver.periodicPhysics,
    mkPrivateNameCore `FV2Main `periodicRun,
    `CFDLean.Exec.FV.Periodic2D.burgersRadius,
    `CFDLean.Exec.FV.Periodic2D.burgersRadius_eq_cellRates,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.advectionRate_eqGeneric,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.advectionMaximumRate_eqGeneric] retiredPeriodicRates

private def retiredPeriodicReconstruction : List Name :=
  [`CFDLean.Exec.Mesh2D.PeriodicMUSCL.rawGradients,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.factors,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.traces,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.noBoundary,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.transfers,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.flux,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.transfersFrom,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.tracesWith,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.transfersWith,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.transfers,
    `CFDLean.Exec.FV.Reconstruction2D.rawGradients_eqGeneric,
    `CFDLean.Exec.FV.Reconstruction2D.factors_eqGeneric,
    `CFDLean.Exec.FV.Reconstruction2D.reconstruct_eq_legacy,
    `CFDLean.Exec.FV.Reconstruction2D.supplied_eq_legacy,
    `CFDLean.Exec.FV.Reconstruction2D.traces_eqGeneric,
    `CFDLean.Exec.FV.Periodic2D.flux_eqGeneric,
    `CFDLean.Exec.FV.Periodic2D.transfers_eqGeneric,
    `CFDLean.Exec.FV.Periodic2D.tracesWith_eqGeneric,
    `CFDLean.Exec.FV.Periodic2D.advectionAdvance_eqGeneric,
    `CFDLean.Exec.FV.Periodic2D.burgersAdvance_eqGeneric,
    `CFDLean.Exec.FV.Periodic2D.burgersTransfersWith_eqGeneric,
    `CFDLean.Exec.FV.Periodic2D.burgersAdvanceWith_eqGeneric]

run_cmd do
  let env ← getEnv
  let leftover := env.constants.fold (fun found name _ =>
    let userName := (privateToUserName? name).getD name
    if retiredPeriodicReconstruction.any (·.isPrefixOf userName) then some name else found)
    (none : Option Name)
  if let some name := leftover then
    throwError "Retired periodic reconstruction or transfer declaration {name} in the active package"
  requireIndependent "Periodic driver, shared reconstruction and real transfer refinements" [
    `FV2Driver.burgersPhysics,
    `FV2Driver.periodicPhysics,
    mkPrivateNameCore `FV2Main `periodicRun,
    `CFDLean.Exec.FV.Periodic2D.burgersRadius_eq_cellRates,
    `CFDLean.Exec.FV.Periodic2D.advectionForwardEuler_refines,
    `CFDLean.Exec.FV.Periodic2D.burgersForwardEuler_refines,
    `CFDLean.Exec.FV.Reconstruction2D.reconstruct_interior,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.rawGradients_refine,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.factors_refine,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.traces_refine,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.transfers_refine,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.residual_refine,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.flux_refines,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.traces_refine,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.transfers_refine,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.residual_refine,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.tracesWith_zero,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.transfersWith_zero,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.residualWith_zero] retiredPeriodicReconstruction

private def retiredGenericFV1D : List Name :=
  [`CFDLean.Exec.FV1D.face, `CFDLean.Exec.FV1D.firstOrderArray, `CFDLean.Exec.FV1D.stepArray]

run_cmd do
  let env ← getEnv
  for name in retiredGenericFV1D do
    if env.contains name then
      throwError "Retired generic FV1D entry point remains in the active package: {name}"

run_cmd
  requireIndependent "Generic periodic FV1D arrays and exact refinements" [
    `CFDLean.Exec.FV1D.eulerStep_dispatch,
    `CFDLean.Exec.FV1D.burgers_stepArray_eq_shared,
    `CFDLean.Exec.FV1D.burgers_stepArray_refines,
    `CFDLean.Exec.FV1D.euler_refines,
    `CFDLean.Exec.burgers_nonuniformStepArray_uniform,
    `CFDLean.Exec.euler_nonuniformStepArray_uniform,
    `CFDLean.Exec.burgersWenoStep_refines,
    `CFDLean.Exec.burgersWenoSsprk2_refines,
    `CFDLean.Exec.burgersWenoSsprk3_refines] retiredGenericFV1D

run_cmd
  requireIndependent "Native periodic FV1D driver and selected stages" [
    `FV1DDriver.burgersPhysics,
    `FV1DDriver.eulerPhysics,
    `FV1DDriver.evolveStep,
    `CFDLean.Exec.FV1D.eulerForwardEuler,
    `CFDLean.Exec.FV1D.burgersStep] retiredGenericFV1D

run_cmd
  requireIndependent "Indexed Euler driver, transfer, refinements and balance" [
    `CFDLean.Exec.Mesh2D.Euler.flux,
    `CFDLean.Exec.Mesh2D.Euler.flux_refines,
    `CFDLean.Exec.Mesh2D.Euler.euler_step_refines,
    `CFDLean.Exec.FV.Fixed2D.eulerTransfer,
    `CFDLean.Exec.FV.Fixed2D.eulerStep_refines,
    `CFDLean.Exec.FV.Contracts.indexed_euler_component_balance,
    mkPrivateNameCore `FV2Main `indexedRun] [`CFDLean.Exec.FV1D.face]

run_cmd
  requireIndependent "One-dimensional Euler interval stage fit and trajectory soundness" [
    `CFDLean.Exec.E1.Interval.sharedAuditedEulerStep_fits,
    `CFDLean.Exec.E1.Interval.checkSharedEuler_sound] [
    `CFDLean.Exec.FV1D.face, `CFDLean.Exec.FV1D.stepArray]

run_cmd
  requireIndependent "Periodic Burgers transfer and driver" [
    `CFDLean.Exec.FV.Instances.burgersDiagonalTransfer, `CFDLean.Exec.Mesh2D.PeriodicBurgers.flux_refines,
    `CFDLean.Exec.FV.Instances.burgersDiagonal_eq_model, `FV2Driver.burgersPhysics] [
    `CFDLean.Exec.FV1D.burgers]

run_cmd do
  let env ← getEnv
  for name in [`CFDLean.Exec.E1.cast_step,
      `CFDLean.Exec.E1.checkStep_sound,
      `CFDLean.Exec.E1.real_cell_bound] do
    if env.contains name then
      throwError "Retired Burgers one-step declaration remains active: {name}"

run_cmd
  requireIndependent "Burgers FE checker and real cell bound" [
    `CFDLean.Exec.E1.checkStep, `CFDLean.Exec.E1.sharedCheckStep_sound,
    `CFDLean.Exec.E1.cast_shared_step,
    `CFDLean.Exec.E1.real_shared_cell_bound] [`CFDLean.Exec.eulerStepArray]

run_cmd
  requireIndependent "Burgers propagation checker and prefix soundness" [
    `CFDLean.Exec.E1.checkPropagation, `CFDLean.Exec.E1.checkPropagation_sound,
    `CFDLean.Exec.E1.checkPropagation_shared_sound] [`CFDLean.Exec.eulerStepArray]

run_cmd
  requireIndependent "Burgers SSPRK3 observations, checker and prefix soundness" [
    `CFDLean.Exec.E1.SSPRK3.observe, `CFDLean.Exec.E1.SSPRK3.checkTrace,
    `CFDLean.Exec.E1.SSPRK3.step_words, `CFDLean.Exec.E1.SSPRK3.checkTrace_shared_sound] [
    `CFDLean.Exec.eulerStepArray, `CFDLean.Exec.ssprk3StepArray]

run_cmd
  requireIndependent "Euler dyadic certificate binding to the observed native driver" [
    `CFDLean.Exec.FV.Contracts.Certification.euler_native_dispatch] [
    `CFDLean.Exec.FV1D.face, `CFDLean.Exec.FV1D.stepArray]

run_cmd
  requireIndependent "Burgers one-dimensional model and native spatial stages" [
    `CFDLean.Exec.FV1D.Compatibility.uniformBurgersFirstOrder,
    `CFDLean.Exec.FV1D.Compatibility.uniformBurgersMUSCL,
    `CFDLean.Exec.FV1D.Compatibility.gradedBurgersMUSCL,
    `CFDLean.Exec.FV1D.Compatibility.burgersWenoProfile,
    `CFDLean.Exec.FV1D.Compatibility.burgersFirstOrderProfile,
    `FV1DDriver.burgersPhysics] [
    `CFDLean.Exec.FV1D.burgers, `CFDLean.Exec.FV1D.face, `CFDLean.Exec.FV1D.stepArray]

run_cmd
  requireIndependent "Common dyadic and shadow Burgers discrete trajectory" [
    `CFDLean.Exec.FV.Contracts.Certification.firstOrder_reference,
    `CFDLean.Exec.FV.Contracts.Certification.decoded_shadow_reference,
    `CFDLean.Exec.FV.Contracts.Certification.firstOrder_weighted_prefix] [
    `CFDLean.Exec.eulerStepArray, `CFDLean.Exec.ssprk3StepArray]

run_cmd
  requireIndependent "Burgers shadow restart checker and trajectory soundness" [
    `CFDLean.Exec.E1.Restart.nativeStages, `CFDLean.Exec.E1.Restart.cast_ratStep,
    `CFDLean.Exec.E1.Restart.checkRestart, `CFDLean.Exec.E1.Restart.checkRestart_sound] [
    `CFDLean.Exec.eulerStepArray, `CFDLean.Exec.ssprk3StepArray, `CFDLean.Exec.FV1D.burgers]

run_cmd
  requireIndependent "Fixed-grid Burgers shadow checker and soundness" [
    `CFDLean.Exec.E1.Shadow.check, `CFDLean.Exec.E1.Shadow.check_sound] [
    `CFDLean.Exec.eulerStepArray, `CFDLean.Exec.ssprk3StepArray, `CFDLean.Exec.FV1D.burgers]

run_cmd
  requireIndependent "Burgers observation binding to the native driver and shadow record" [
    `FV1DDriver.burgersPhysics_fe_eq_profile, `FV1DDriver.burgersPhysics_firstOrder_observed,
    `CFDLean.Exec.FV.Contracts.Certification.firstOrder_native_dispatch,
    `CFDLean.Exec.FV.Contracts.Certification.reconstructed_output] [
    `CFDLean.Exec.eulerStepArray, `CFDLean.Exec.ssprk3StepArray, `CFDLean.Exec.FV1D.burgers,
    `CFDLean.Exec.FV1D.burgersStep, `FV1DDriver.burgersPhysics_step_eq_legacy,
    `FV1DDriver.burgersPhysics_fe_eq_legacy,
    `CFDLean.Exec.FV.Contracts.Certification.firstOrder_step_dispatch]

open CFDLean.Exec FV1D.Compatibility in
/-- Each observed native method executes the schedule named by the uniform Burgers manifest proof. -/
example (method : FV1D.TimeIntegrator) (dx dt : Float) (u : Array Float) :
    let physics := FV1DDriver.burgersPhysics .firstOrder (.uniform dx) u.size
    FV1DDriver.observedStep (M := Id) method (fun _ _ => ()) (physics.fe dt) physics.blend u =
      uniformBurgersSchedule method dx dt u :=
  FV1DDriver.burgersPhysics_firstOrder_observed method dx dt u

run_cmd
  requireIndependent "Shared Burgers profile and MUSCL bindings" [
    `CFDLean.Exec.FV.Contracts.burgers_profile_eq,
    `CFDLean.Exec.E1.Interval.auditedStep_fits,
    `CFDLean.Exec.E1.Interval.sharedMusclStep_eq] [
    `CFDLean.Exec.eulerStepArray, `CFDLean.Exec.ssprk2StepArray, `CFDLean.Exec.ssprk3StepArray,
    `CFDLean.Exec.FV1D.burgersStep_dispatch]

run_cmd
  requireIndependent "Shared Burgers E0 bridge and selector dispatch" [
    `CFDLean.Verification.BurgersE0SharedVerify.real_scalar_is_standard,
    `CFDLean.Verification.BurgersE0SharedVerify.kernel_flux_is_rusanov,
    `CFDLean.Verification.BurgersE0SharedVerify.sum_diagnostic,
    `CFDLean.Verification.BurgersE0SharedVerify.total_variation_diagnostic,
    `CFDLean.Verification.BurgersE0SharedVerify.euler_step_refines,
    `CFDLean.Verification.BurgersE0SharedVerify.ssprk3_step_refines,
    `CFDLean.Verification.BurgersE0SharedVerify.ssprk3_run_refines,
    `CFDLean.Verification.BurgersE0SharedVerify.ssprk3_run_bounds,
    `CFDLean.Verification.BurgersE0SharedVerify.ssprk3_run_sum,
    `CFDLean.Verification.BurgersE0SharedVerify.ssprk3_run_total_variation,
    `CFDLean.Exec.FV1D.burgersStep_shared_dispatch] [
    `CFDLean.Exec.eulerStepArray, `CFDLean.Exec.ssprk2StepArray, `CFDLean.Exec.ssprk3StepArray,
    `CFDLean.Exec.FV1D.burgersStep_dispatch]

run_cmd
  requireIndependent "Uniform Burgers FE and autonomous SSP successors" [
    `CFDLean.Exec.FV1D.Compatibility.uniformBurgersSchedule,
    `CFDLean.Exec.FV.Contracts.uniformBurgersSchedule_refines,
    `CFDLean.Exec.FV.Contracts.uniformBurgersSchedule_size,
    `CFDLean.Exec.FV.Contracts.run_uniformBurgersSchedule_stable,
    `CFDLean.Exec.FV.Contracts.run_uniformBurgersSchedule_sum] [
    `CFDLean.Exec.eulerStepArray, `CFDLean.Exec.ssprk2StepArray, `CFDLean.Exec.ssprk3StepArray,
    `CFDLean.Exec.FV1D.burgers, `CFDLean.Exec.FV1D.burgersStep, `CFDLean.Exec.FV1D.face]

run_cmd
  requireIndependent "Projected periodic Burgers transfer" [
    `CFDLean.Exec.FV.Instances.burgersDiagonalTransfer,
    `CFDLean.Exec.FV.Instances.burgersDiagonalTransfer_apply,
    `CFDLean.Exec.FV.Periodic2D.burgersTransfer] [
    `CFDLean.Exec.FV.Internal.rusanovScalar2DProfile]

run_cmd do
  let env ← getEnv
  for name in [`CFDLean.Exec.eulerStepArray, `CFDLean.Exec.ssprk2StepArray,
      `CFDLean.Exec.ssprk3StepArray, `CFDLean.Exec.FV1D.burgersStep_dispatch,
      `CFDLean.Exec.FV1D.burgers_refines, `CFDLean.Exec.E1.Interval.Method.step,
      `CFDLean.Exec.E1.Interval.euler_encloses,
      `CFDLean.Exec.E1.Interval.ssprk3_encloses,
      `CFDLean.Exec.E1.Interval.checkBurgers,
      `CFDLean.Exec.E1.Interval.checkBurgers_sound,
      `CFDLean.Exec.E1.Interval.directBurgersAdapter_eq,
      `CFDLean.Exec.E1.Interval.checkDirectBurgers_eq,
      `CFDLean.Exec.E1.Interval.burgersAdapter,
      `CFDLean.Exec.E1.Interval.burgersExact] do
    if env.contains name then
      throwError "Retired Burgers interval declaration remains active: {name}"

run_cmd
  requireIndependent "Dyadic Burgers checkers and shared enclosure proofs" [
    `CFDLean.Exec.E1.Interval.Method.sharedStep,
    `CFDLean.Exec.E1.Interval.directBurgersAdapter,
    `CFDLean.Exec.E1.Interval.checkDirectBurgers,
    `CFDLean.Exec.E1.Interval.checkDirectBurgers_sound,
    `CFDLean.Exec.E1.Interval.checkSharedBurgers_sound,
    `CFDLean.Exec.E1.Interval.uniformBurgersFirstOrder_related,
    `CFDLean.Exec.E1.Interval.uniformBurgersSSPRK3_related] [
    `CFDLean.Exec.E1.Interval.Method.step,
    `CFDLean.Exec.E1.Interval.euler_encloses,
    `CFDLean.Exec.E1.Interval.ssprk3_encloses,
    `CFDLean.Exec.eulerStepArray,
    `CFDLean.Exec.ssprk3StepArray]

run_cmd
  requireIndependent "Shared E1M limiter certificate and cast" [
    `CFDLean.Exec.E1.E1M.checkSharedLimiterStep,
    `CFDLean.Exec.E1.E1M.checkSharedLimiterStep_sound,
    `CFDLean.Exec.E1.E1M.cast_sharedLimiterStep] [
    `CFDLean.Exec.E1.E1M.checkLimiterStep,
    `CFDLean.Exec.E1.E1M.checkLimiterStep_sound,
    `CFDLean.Exec.E1.E1M.cast_limiterEulerStepArray,
    `CFDLean.Exec.limiterEulerStepArray]

run_cmd do
  let env ← getEnv
  for name in [`CFDLean.Exec.E1.E1M.checkLimiterStep, `CFDLean.Exec.E1.E1M.checkLimiterStep_sound,
      `CFDLean.Exec.E1.E1M.checkSharedLimiterStep_eq, `CFDLean.Exec.E1.E1M.cast_limiterEulerStepArray] do
    if env.contains name then
      throwError "Archived E1M binding remains in the active package: {name}"

run_cmd
  requireIndependent "Shared periodic 2D SSP refinement" [
    `CFDLean.Exec.FV.Periodic2D.advectionSSP_refines,
    `CFDLean.Exec.FV.Periodic2D.burgersSSP_refines] [
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.ssprk2, `CFDLean.Exec.Mesh2D.PeriodicMUSCL.ssprk3,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.ssprk2, `CFDLean.Exec.Mesh2D.PeriodicBurgers.ssprk3]

run_cmd
  requireIndependent "Shared supplied-factor zero reduction" [
    `CFDLean.Exec.FV.Periodic2D.burgersForwardEulerWith_zero] [
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.forwardEulerWith,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.forwardEuler]

run_cmd
  requireIndependent "Shared periodic 2D FE refinements and SSP successors" [
    `CFDLean.Exec.FV.Periodic2D.advectionForwardEuler_refines,
    `CFDLean.Exec.FV.Periodic2D.burgersForwardEuler_refines,
    `CFDLean.Exec.FV.Periodic2D.blendVectors_get,
    `CFDLean.Exec.FV.Periodic2D.advectionSSP_refines,
    `CFDLean.Exec.FV.Periodic2D.burgersSSP_refines] [
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.forwardEuler,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.forwardEuler,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.forwardEulerWith,
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.blend]

run_cmd
  requireIndependent "Shared periodic 2D SSP refinement" [
    `CFDLean.Exec.FV.Periodic2D.advectionSSP_refines,
    `CFDLean.Exec.FV.Periodic2D.advectionSSP_invariants,
    `CFDLean.Exec.FV.Periodic2D.burgersSSP_refines] [
    `CFDLean.Exec.Mesh2D.PeriodicMUSCL.ssprk2, `CFDLean.Exec.Mesh2D.PeriodicMUSCL.ssprk3,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.ssprk2, `CFDLean.Exec.Mesh2D.PeriodicBurgers.ssprk3]

run_cmd
  requireIndependent "Shared tableaux for supplied factors and their zero reduction" [
    `CFDLean.Exec.FV.Periodic2D.burgersForwardEulerWith_zero,
    `CFDLean.Exec.FV.Periodic2D.burgersSSPWith_zero,
    `CFDLean.Exec.FV.Periodic2D.burgersSSPWith_refines] [
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.ssprk2With,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.ssprk3With,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.forwardEulerWith,
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.forwardEuler]
