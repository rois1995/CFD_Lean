import Lean
import FV2Main
import FV1DUnifiedDriver
import CFDLean.Exec.FV.Contracts.IndexedBalance
import CFDLean.Exec.FV.Indexed2DRefinement
import CFDLean.Exec.E1.EulerIntervalTrajectory
import CFDLean.Exec.E1.SharedStep
import CFDLean.Exec.E1.SharedPropagation
import CFDLean.Exec.E1.SharedSSPRK3
import CFDLean.Exec.E1.RestartSoundness
import CFDLean.Exec.E1.ShadowBurgers
import CFDLean.Exec.FV.Contracts.DyadicEvidence
import CFDLean.Verification.ContractsBurgersUniform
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

open CFDLean.Exec in
-- Keep the compiled-model equality available here until the legacy array bodies are archived.
example (m : E1.Interval.Method) (dx dt : Float) (u : Array Float) :
    E1.Restart.nativeStages m dx dt u = match m with
      | .forwardEuler => #[eulerStepArray dx dt u]
      | .ssprk3 => (FV.ssprk3Slots (0 : Float) (eulerStepArray dx dt) axpby u).toArray := by
  have step_eq : E1.Interval.Method.sharedStep .forwardEuler dx dt = eulerStepArray dx dt :=
    funext (E1.Interval.Method.sharedStep_eq .forwardEuler dx dt)
  cases m <;> simp only [E1.Restart.nativeStages, step_eq]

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

section UnusedArithmeticProfiles

open CFDLean.Exec FV

variable {α S T Area : Type} [Scalar α]

example :
    FV.Internal.ArithmeticProfile.divideCentral .fixedEuler2D =
      FV.Internal.ArithmeticProfile.divideCentral .canonical ∧
    FV.Internal.ArithmeticProfile.divideCentral .periodicAdvection2D =
      FV.Internal.ArithmeticProfile.divideCentral .canonical ∧
    FV.Internal.ArithmeticProfile.unscaledDifferences .fixedEuler2D =
      FV.Internal.ArithmeticProfile.unscaledDifferences .canonical ∧
    FV.Internal.ArithmeticProfile.unscaledDifferences .periodicAdvection2D =
      FV.Internal.ArithmeticProfile.unscaledDifferences .canonical :=
  ⟨rfl, rfl, rfl, rfl⟩

example (model : FV.Model α Area S) (coordinates : Components α S) (half : α) :
    FV.Internal.rusanovProfile .fixedEuler2D model coordinates half =
      FV.Internal.rusanovProfile .canonical model coordinates half ∧
    FV.Internal.rusanovProfile .periodicAdvection2D model coordinates half =
      FV.Internal.rusanovProfile .canonical model coordinates half :=
  ⟨rfl, rfl⟩

example (model : FV.Model α Area α) (physical : α → α) (project : Area → α → α) :
    FV.Internal.rusanovScalar2DProfile .fixedEuler2D model physical project =
      FV.Internal.rusanovScalar2DProfile .canonical model physical project ∧
    FV.Internal.rusanovScalar2DProfile .periodicAdvection2D model physical project =
      FV.Internal.rusanovScalar2DProfile .canonical model physical project :=
  ⟨rfl, rfl⟩

example {m : Mesh α} (model : FV.Model α m.Area S) (indices : CellIndex m)
    (gather : (m.Face → S) → CellField m S)
    (traces : CellField m S → m.Incidence → S) (flux : NumericalTransfer m.Area S)
    (exterior : ExteriorTrace T m S) (time : T) (state : CellField m S) :
    FV.Internal.fvResidualProfile .fixedEuler2D model indices gather traces flux exterior time state =
      FV.Internal.fvResidualProfile .canonical model indices gather traces flux exterior time state ∧
    FV.Internal.fvResidualProfile .periodicAdvection2D model indices gather traces flux exterior time state =
      FV.Internal.fvResidualProfile .canonical model indices gather traces flux exterior time state :=
  ⟨rfl, rfl⟩

example {m : Mesh α} (model : FV.Model α m.Area S) (coordinates : Components α S)
    (op : SemiDiscrete α (CellField m S)) (time dt : α) (state : CellField m S) :
    FV.Internal.advanceProfile .fixedEuler2D model coordinates op time dt state =
      FV.Internal.advanceProfile .canonical model coordinates op time dt state ∧
    FV.Internal.advanceProfile .periodicAdvection2D model coordinates op time dt state =
      FV.Internal.advanceProfile .canonical model coordinates op time dt state :=
  ⟨rfl, rfl⟩

example {n : Nat} (width : Fin n → α) (one : α) (model : FV.Model α α S)
    (coordinates : Components α S) (reconstruct : ScalarReconstruction (Periodic1D.mesh width one))
    (stencil : Fin n → Array (Fin n)) (flux : NumericalTransfer α S) (time dt : α) (state : Fin n → S) :
    FV.Internal.advanceIndexedProfile .fixedEuler2D width one model coordinates reconstruct stencil flux time dt state =
      FV.Internal.advanceIndexedProfile .canonical width one model coordinates reconstruct stencil flux time dt state ∧
    FV.Internal.advanceIndexedProfile .periodicAdvection2D width one model coordinates reconstruct stencil flux time dt state =
      FV.Internal.advanceIndexedProfile .canonical width one model coordinates reconstruct stencil flux time dt state :=
  ⟨rfl, rfl⟩

example {n : Nat} (width : Fin n → α) (one : α) (limiter : α → α → α) :
    (FV.Internal.muscl1D .fixedEuler2D limiter : ScalarReconstruction (Periodic1D.mesh width one)) =
      FV.Internal.muscl1D .canonical limiter ∧
    (FV.Internal.muscl1D .periodicAdvection2D limiter : ScalarReconstruction (Periodic1D.mesh width one)) =
      FV.Internal.muscl1D .canonical limiter :=
  ⟨rfl, rfl⟩

example {n : Nat} (width : Fin n → α) (one : α) (model : FV.Model α α S)
    (coordinates : Components α S) (reconstruct : ScalarReconstruction (Periodic1D.mesh width one))
    (stencil : Fin n → Array (Fin n)) (half time dt : α) (state : Fin n → S) :
    FV.Internal.periodicStep .fixedEuler2D width one model coordinates reconstruct stencil half time dt state =
      FV.Internal.periodicStep .canonical width one model coordinates reconstruct stencil half time dt state ∧
    FV.Internal.periodicStep .periodicAdvection2D width one model coordinates reconstruct stencil half time dt state =
      FV.Internal.periodicStep .canonical width one model coordinates reconstruct stencil half time dt state :=
  ⟨rfl, rfl⟩

end UnusedArithmeticProfiles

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
    `CFDLean.Exec.Mesh2D.PeriodicBurgers.flux, `CFDLean.Exec.Mesh2D.PeriodicBurgers.flux_refines,
    `CFDLean.Exec.FV.Instances.burgersDiagonal_eq_model, `FV2Driver.burgersPhysics] [
    `CFDLean.Exec.FV1D.burgers]

run_cmd
  requireIndependent "Burgers FE checker and real cell bound" [
    `CFDLean.Exec.E1.checkStep, `CFDLean.Exec.E1.sharedCheckStep_sound,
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
