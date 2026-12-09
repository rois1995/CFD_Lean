import CFDLean.Exec.FV.Indexed2DRefinement

noncomputable section
namespace CFDLean.Exec.FV.Contracts

open Mesh2D (Area Values)
open Fixed2D
open scoped BigOperators

variable {S : Type} [AddCommGroup S] [Module ℝ S] {n ni nb : ℕ}
variable (records : Mesh2D.Mesh ℝ n ni nb) (topology : Indexed2D.Topology ℝ n ni nb)
variable (model : Model ℝ (Area ℝ) S) (hZero : model.zero = 0) (hAdd : model.add = (· + ·))
  (hSub : model.sub = (· - ·)) (hScale : model.scale = (· • ·))
variable (positive : ∀ i : Fin n, 0 < records.volume[i])
variable (components : Components ℝ S) (flux : NumericalTransfer (Area ℝ) S)
variable (dt : ℝ) (u : Values S n) (ext : Values S nb)

include hZero hAdd hSub hScale positive in
/-- The measured loss uses the boundary fluxes returned with this step. -/
theorem indexed_step_balance :
    let out := firstOrderStep records topology model components flux 1 dt u ext
    ∑ i : Fin n, records.volume[i] • out.1[i] =
      (∑ i : Fin n, records.volume[i] • u[i]) - dt • ∑ b : Fin nb, out.2.2[b] := by
  exact advance_amount_balance records topology model hZero hAdd hSub hScale positive dt u _ _

include hZero hAdd hSub hScale positive in
theorem indexed_stored_balance (roundTrip : ∀ x, components.pack (components.unpack x) = x) :
    let out := firstOrderStepStored records topology model components flux 1 dt u ext
    ∑ i : Fin n, records.volume[i] • out.1[i] =
      (∑ i : Fin n, records.volume[i] • u[i]) - dt • ∑ b : Fin nb, out.2.2[b] := by
  rw [firstOrderStepStored_eq records topology model components flux 1 dt u ext roundTrip]
  exact indexed_step_balance records topology model hZero hAdd hSub hScale positive components flux dt u ext

include hZero hAdd hSub hScale positive in
theorem indexed_observable_balance (observe : S →ₗ[ℝ] ℝ) :
    let out := firstOrderStep records topology model components flux 1 dt u ext
    ∑ i : Fin n, records.volume[i] * observe out.1[i] =
      (∑ i : Fin n, records.volume[i] * observe u[i]) - dt * ∑ b : Fin nb, observe out.2.2[b] := by
  simpa only [map_sum, map_sub, LinearMap.map_smul, smul_eq_mul] using congrArg observe
    (indexed_step_balance records topology model hZero hAdd hSub hScale positive components flux dt u ext)

theorem indexed_euler_component_balance (γ dt : ℝ)
    (admissible : Mesh2D.Euler.State ℝ → Prop) (test : Mesh2D.Euler.State ℝ → Bool)
    (u : Values (Mesh2D.Euler.State ℝ) n) (ext : Values (Mesh2D.Euler.State ℝ) nb)
    (positive : ∀ i : Fin n, 0 < records.volume[i]) (k : Fin 4) :
    let out := firstOrderStepStored records topology (eulerModel γ abs Real.sqrt max admissible test)
      (conservedComponents ℝ 4) (eulerTransfer γ abs Real.sqrt max admissible test) 1 dt u ext
    ∑ i : Fin n, records.volume[i] * out.1[i] k =
      (∑ i : Fin n, records.volume[i] * u[i] k) - dt * ∑ b : Fin nb, out.2.2[b] k := by
  rw [firstOrderStepStored_eq _ _ _ _ _ _ _ _ _ (fun _ => rfl)]
  exact indexed_observable_balance records topology _ rfl rfl rfl rfl positive _ _ dt u ext
    (LinearMap.proj k : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)

end CFDLean.Exec.FV.Contracts
