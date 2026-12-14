import CFDLean.Exec.FV1DUnifiedSSP
import CFDLean.Verification.BurgersE0SharedChallenge
import CFDLean.Verification.ContractsBurgersUniform

noncomputable section

namespace CFDLean.Verification.BurgersE0SharedVerify

open BurgersE0SharedChallenge
open CFDLean.Burgers CFDLean.Periodic
open scoped BigOperators
open CFDLean.Exec.FV.Contracts

/-- The trusted representation relation is the implemented one. -/
private theorem represents_iff {n : ℕ} (a : Array ℝ) (u : Fin n → ℝ) :
    BurgersE0SharedChallenge.Represents a u ↔ Exec.Represents a u :=
  ⟨fun h => ⟨h.1, fun i => h.2 i (h.1 ▸ i.isLt)⟩, fun ⟨hs, h⟩ => ⟨hs, fun i _ => h i⟩⟩

/-- The trusted Euler step on `Fin n` is the Rusanov Euler map on `finGrid n`. -/
private theorem eulerStep_eq {n : ℕ} [NeZero n] (dx dt : ℝ) :
    BurgersE0SharedChallenge.eulerStep (n := n) dx dt = Rusanov.eulerStep (Exec.finGrid n) dx dt := by
  funext u i
  simp [BurgersE0SharedChallenge.eulerStep, BurgersE0SharedChallenge.rusanov, BurgersE0SharedChallenge.burgersFlux,
    BurgersE0SharedChallenge.rusanovWaveSpeed, Rusanov.eulerStep, Time.ForwardEuler.step, Scalar.FiniteVolume.rhs,
    Scalar.FiniteVolume.interfaceFlux, Rusanov.numericalFlux, Rusanov.eval, Rusanov.waveSpeed, physicalFlux,
    Exec.finGrid, Grid.prev, sub_eq_add_neg]

theorem real_scalar_is_standard : BurgersE0SharedChallenge.RealScalarIsStandard :=
  fun x y => Exec.instScalarReal_standard x y

theorem kernel_flux_is_rusanov : BurgersE0SharedChallenge.KernelFluxIsRusanov :=
  fun uL uR => Exec.rusanov_eq uL uR

theorem euler_step_refines : EulerStepRefines := by
  intro n _ dx dt a u h
  rw [eulerStep_eq]
  exact (represents_iff _ _).mpr (Exec.uniformBurgersFirstOrder_refines dx dt ((represents_iff _ _).mp h))

theorem ssprk3_step_refines : SSPRK3StepRefines := by
  intro n _ dx dt a u h
  rw [eulerStep_eq]
  exact (represents_iff _ _).mpr (Exec.uniformBurgersSSPRK3_refines dx dt ((represents_iff _ _).mp h))

theorem ssprk3_run_refines : SSPRK3RunRefines := by
  intro n _ dx dt a u k h
  rw [eulerStep_eq]
  exact (represents_iff _ _).mpr
    (Exec.run_refines (fun _ _ hStep => Exec.uniformBurgersSSPRK3_refines dx dt hStep)
      k ((represents_iff _ _).mp h))

theorem sum_diagnostic : BurgersE0SharedChallenge.SumDiagnostic := by
  intro n a u h
  exact Exec.sumArray_eq ((represents_iff _ _).mp h)

theorem total_variation_diagnostic : BurgersE0SharedChallenge.TotalVariationDiagnostic := by
  intro n _ a u h
  rw [Exec.totalVariationArray_eq ((represents_iff _ _).mp h)]
  simp [Scalar.FiniteVolume.totalVariation, Exec.finGrid]

theorem ssprk3_run_bounds : SSPRK3RunBounds := by
  intro dx dt m M a k hdx hdt hcfl hb
  exact (run_uniformBurgersSchedule_stable .ssprk3 dx dt m M hdx hdt hcfl a hb k).1

theorem ssprk3_run_sum : SSPRK3RunSum := by
  intro dx dt a k hdx
  exact run_uniformBurgersSchedule_sum .ssprk3 dx dt hdx a k

theorem ssprk3_run_total_variation : SSPRK3RunTotalVariation := by
  intro dx dt m M a k hdx hdt hcfl hb
  exact (run_uniformBurgersSchedule_stable .ssprk3 dx dt m M hdx hdt hcfl a hb k).2

end CFDLean.Verification.BurgersE0SharedVerify

namespace CFDLean.Exec.FV1D

open _root_.CFDLean.Exec.Scalar

variable {α : Type} [Scalar α] [ScalarSign α] [∀ n, OfNat α n]

/-- U-I. Every Burgers selector combination reduces to its specified shared path. -/
theorem burgersStep_shared_dispatch (reconstruction : ReconstructionOption α) (integrator : TimeIntegrator)
    (mesh : MeshOption α) (dt : α) (u : Array α) :
    burgersStep reconstruction integrator mesh dt u =
      match reconstruction with
      | .firstOrder =>
        match mesh, integrator with
        | .uniform dx, method => Compatibility.uniformBurgersSchedule method dx dt u
        | .explicit w, .forwardEuler => nonuniformStepArray burgers half dt w u
        | .explicit w, .ssprk2 => burgersNonuniformSsprk2 dt w u
        | .explicit w, .ssprk3 => burgersNonuniformSsprk3 dt w u
      | .muscl L =>
        match mesh, integrator with
        | .uniform dx, .forwardEuler => limiterEulerStepArray L dx dt u
        | .uniform dx, .ssprk2 => limiterSsprk2StepArray L dx dt u
        | .uniform dx, .ssprk3 => limiterSsprk3StepArray L dx dt u
        | .explicit w, .forwardEuler => nuLimiterEulerStepArray L dt w u
        | .explicit w, .ssprk2 => nuLimiterSsprk2StepArray L dt w u
        | .explicit w, .ssprk3 => nuLimiterSsprk3StepArray L dt w u
      | .wenoJS5 ε =>
        let w := mesh.toWidths u.size
        match integrator with
        | .forwardEuler => burgersWenoStep ε dt w u
        | .ssprk2 => burgersWenoSsprk2 ε dt w u
        | .ssprk3 => burgersWenoSsprk3 ε dt w u := by
  cases reconstruction <;> cases mesh <;> cases integrator <;> rfl

end CFDLean.Exec.FV1D
