import CFDLean.Exec.E1.SharedIntervalLimiter
import CFDLean.Exec.FV.Contracts.DyadicEvidence

namespace CFDLean.Exec.FV.Contracts.HighOrderBinary64

open CFDLean.Exec.FV1D CFDLean.Exec.FV1D.Compatibility
variable {α : Type}

inductive Method where
  | musclVanLeer
  | wenoJS5
  deriving DecidableEq

def Method.reconstruction (method : Method) (epsilon : α) : ReconstructionOption α :=
  match method with
  | .musclVanLeer => .muscl .vanLeer
  | .wenoJS5 => .wenoJS5 epsilon

def Method.forward [Scalar α] [ScalarSign α] [∀ n, OfNat α n]
    (method : Method) (epsilon width dt : α) (cells : Nat) (state : Array α) : Array α :=
  match method with
  | .musclVanLeer => uniformBurgersMUSCL (limiterSlope .vanLeer) width dt state
  | .wenoJS5 => burgersWenoProfile epsilon dt ((MeshOption.uniform width).toWidths cells) state

/-- Slot zero is the input. The next five slots are the FE, FE, blend, FE
and blend outputs in the shared autonomous SSPRK3 tableau. -/
def stages [Scalar α] [ScalarSign α] [∀ n, OfNat α n]
    (method : Method) (epsilon width dt : α) (state : Array α) : _root_.Vector (Array α) 6 :=
  runTableau.evaluate (M := Id) (ssprk3Tableau (@Zero.zero α Scalar.toZero))
    (T := Unit) (fun _ _ _ => ()) (fun _ _ _ => method.forward epsilon width dt state.size)
    (fun _ => axpby) () () state 5 (Nat.le_refl 5)

theorem reference_uses_shared_tableau [Scalar α] [ScalarSign α] [∀ n, OfNat α n]
    (method : Method) (epsilon width dt : α) (state : Array α) :
    (stages method epsilon width dt state)[5] =
      burgersStep (method.reconstruction epsilon) .ssprk3 (.uniform width) dt state := by
  change runLegacySchedule .ssprk3 (method.forward epsilon width dt state.size) axpby state = _
  rw [burgersStep_eqGeneric]
  cases method <;> rfl

/-- Reconstruct the binary64 stages using the selected driver's native actions. -/
def nativeStages (method : Method) (epsilon width dt : Float) (state : Array Float) :
    _root_.Vector (Array Float) 6 :=
  let physics := FV1DDriver.burgersPhysics (method.reconstruction epsilon) (.uniform width) state.size
  runTableau.evaluate (M := Id) (ssprk3Tableau (0 : Float)) (T := Unit)
    (fun _ _ _ => ()) (fun _ _ _ => physics.fe dt) (fun _ => physics.blend)
    () () state 5 (Nat.le_refl 5)

theorem native_output_reference (method : Method) (epsilon width dt : Float) (state : Array Float) :
    (nativeStages method epsilon width dt state)[5] =
      (stages method epsilon width dt state)[5] := by
  rw [reference_uses_shared_tableau, ← FV1DDriver.burgersPhysics_step_eq_legacy]
  rfl

/-- The real trajectory consumes the saved timestep values, in order. -/
noncomputable def realPrefix (method : Method) (epsilon width : ℚ) (initial : Array ℝ)
    (timesteps : List ℚ) : Array ℝ :=
  timesteps.foldl (fun state (dt : ℚ) => (stages method (epsilon : ℝ) (width : ℝ) (dt : ℝ) state)[5])
    initial

theorem realPrefix_snoc (method : Method) (epsilon width dt : ℚ) (initial : Array ℝ)
    (timesteps : List ℚ) :
    realPrefix method epsilon width initial (timesteps ++ [dt]) =
      burgersStep (method.reconstruction (epsilon : ℝ)) .ssprk3 (.uniform (width : ℝ))
        (dt : ℝ) (realPrefix method epsilon width initial timesteps) := by
  change List.foldl
    (fun state (step : ℚ) => (stages method (epsilon : ℝ) (width : ℝ) (step : ℝ) state)[5])
    initial (timesteps ++ [dt]) = _
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, reference_uses_shared_tableau]
  rfl

end CFDLean.Exec.FV.Contracts.HighOrderBinary64
