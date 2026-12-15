import CFDLean.Exec.E1.EulerIntervalTrajectory
import CFDLean.Exec.FV.Contracts.Multidimensional.Stages
import FV1DUnifiedDriver

/-! Binding of MD64's line methods to the ordinary shared .fv1d Euler profiles. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.FV1D CFDLean.Exec.FV1D.Compatibility

inductive EulerLineMethod where
  | firstOrder
  | vanLeer
  | weno
  deriving DecidableEq, Repr

def EulerLineMethod.reconstruction {α : Type} (m : EulerLineMethod) (epsilon : α) : ReconstructionOption α :=
  match m with
  | .firstOrder => .firstOrder
  | .vanLeer => .muscl .vanLeer
  | .weno => .wenoJS5 epsilon

def eulerLineForward {α : Type} [Scalar α] [ScalarSign α] [∀ k, OfNat α k]
    (method : EulerLineMethod) (dx gamma epsilon : α) (sqrt : α → α) (valid : EulerState α → Bool)
    (dt : α) (u : Array (EulerState α)) : Array (EulerState α) :=
  eulerProfileForward (method.reconstruction epsilon) (.uniform dx) gamma sqrt valid dt u

theorem eulerLine_firstOrder_eq_native (dx gamma epsilon dt : Float) (valid : EulerState Float → Bool)
    (u : Array (EulerState Float)) :
    (FV1DDriver.eulerPhysics .firstOrder (.uniform dx) u.size gamma valid).fe dt u =
      eulerLineForward .firstOrder dx gamma epsilon Float.sqrt valid dt u :=
  FV1DDriver.eulerPhysics_fe_eq_profile .firstOrder (.uniform dx) gamma valid dt u

theorem eulerLine_muscl_eq_native (dx gamma epsilon dt : Float) (valid : EulerState Float → Bool)
    (u : Array (EulerState Float)) :
    (FV1DDriver.eulerPhysics (.muscl .vanLeer) (.uniform dx) u.size gamma valid).fe dt u =
      eulerLineForward .vanLeer dx gamma epsilon Float.sqrt valid dt u :=
  FV1DDriver.eulerPhysics_fe_eq_profile (.muscl .vanLeer) (.uniform dx) gamma valid dt u

theorem eulerLine_weno_eq_native (dx gamma epsilon dt : Float) (valid : EulerState Float → Bool)
    (u : Array (EulerState Float)) :
    (FV1DDriver.eulerPhysics (.wenoJS5 epsilon) (.uniform dx) u.size gamma valid).fe dt u =
      eulerLineForward .weno dx gamma epsilon Float.sqrt valid dt u :=
  FV1DDriver.eulerPhysics_fe_eq_profile (.wenoJS5 epsilon) (.uniform dx) gamma valid dt u

theorem eulerLine_observed_eq_native (method : EulerLineMethod) (dx gamma epsilon dt : Float)
    (valid : EulerState Float → Bool) (u : Array (EulerState Float)) :
    let physics := FV1DDriver.eulerPhysics (method.reconstruction epsilon) (.uniform dx) u.size gamma valid
    (stages (physics.fe dt) physics.blend u)[5] =
      eulerProfileStepWithTime (method.reconstruction epsilon) .ssprk3 (.uniform dx)
        gamma Float.sqrt valid dt u := by
  dsimp only
  rw [stages_last, FV1DDriver.eulerPhysics_step_eq_legacy, eulerStep_eqGeneric]

end CFDLean.Exec.FV.Contracts.Multidimensional
