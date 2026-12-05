import CFDLean.Exec.FV.Periodic1D
import CFDLean.Exec.ReconstructedKernel
import Init.Omega

/-! The 1D gather realization and the arithmetic expressions required by the legacy FE kernels. -/

namespace CFDLean.Exec.FV1D.Compatibility

variable {α S : Type}

private theorem nextOfPrevious {n : Nat} (i : Fin n) : nextIdx (prevIdx i) = i := by
  apply Fin.ext
  have inRange := i.isLt
  simp only [nextIdx, prevIdx]
  rw [Nat.mod_add_mod, show i.val + n - 1 + 1 = i.val + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt inRange]

private theorem previousOfNext {n : Nat} (i : Fin n) : prevIdx (nextIdx i) = i := by
  apply Fin.ext
  have inRange := i.isLt
  simp only [nextIdx, prevIdx]
  rw [Nat.add_sub_assoc (by omega : 1 ≤ n), Nat.mod_add_mod,
    show i.val + 1 + (n - 1) = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt inRange]

private def gatheredStep (sub : S → S → S) (flux : S → S → S) (u : Array S)
    (traces : Fin u.size → S × S) (update : Fin u.size → S → S) : Array S :=
  let pairs := Vector.ofFn traces
  let residual := FV.Periodic1D.gather sub fun i => flux (pairs.get i).2 (pairs.get (nextIdx i)).1
  Array.ofFn fun i => update i (residual i)

private theorem gatherTracePairs {u : Array S} (sub : S → S → S) (flux : S → S → S)
    (traces : Fin u.size → S × S) (i : Fin u.size) :
    (FV.Periodic1D.gather sub
      (fun j => flux ((Vector.ofFn traces).get j).2 ((Vector.ofFn traces).get (nextIdx j)).1)) i =
    sub (flux (traces i).2 (traces (nextIdx i)).1) (flux (traces (prevIdx i)).2 (traces i).1) := by
  simp [Vector.get, nextOfPrevious]
  rfl

/-- Use the legacy half convention and weighted update over the common periodic gather. -/
def advanceGather [Mul α] [Div α] (model : FV1D.Model α S) (half dt : α)
    (u : Array S) (width : Fin u.size → α) (traces : Fin u.size → S × S) : Array S :=
  gatheredStep model.sub (FV1D.face model half) u traces
    (fun i residual => model.sub u[i] (model.scale (dt / width i) residual))

theorem stepArray_eqGeneric [Mul α] [Div α] (model : FV1D.Model α S)
    (half dx dt : α) (u : Array S) :
    FV1D.stepArray model half dx dt u =
      advanceGather model half dt u (fun _ => dx) (fun i => (u[i], u[i])) := by
  unfold FV1D.stepArray advanceGather gatheredStep
  congr 1
  funext i
  rw [gatherTracePairs]
  rfl

theorem nonuniformStepArray_eqGeneric [Mul α] [Div α] [Zero α] (model : FV1D.Model α S)
    (half dt : α) (w : Array α) (u : Array S) :
    FV1D.nonuniformStepArray model half dt w u =
      advanceGather model half dt u (fun i => widthAt w i.val) (fun i => (u[i], u[i])) := by
  unfold FV1D.nonuniformStepArray advanceGather gatheredStep
  congr 1
  funext i
  rw [gatherTracePairs]
  rfl

theorem reconstructedStep_eqGeneric [Mul α] [Div α] [Zero α] (model : FV1D.Model α S)
    (half dt : α) (w : Array α) (u : Array S) (traces : Fin u.size → S × S) :
    reconstructedStep model half dt w u traces =
      advanceGather model half dt u (fun i => widthAt w i.val) traces := rfl

variable [Scalar α]

/-- Preserve Burgers' division and negation order while sharing the periodic residual assembly. -/
def advanceUniformBurgers (dx dt : α) (u : Array α)
    (traces : Fin u.size → α × α) : Array α :=
  gatheredStep (· - ·) Scalar.rusanov u traces
    (fun i residual => u[i] + dt * (-residual / dx))

theorem eulerStepArray_eqGeneric (dx dt : α) (u : Array α) :
    eulerStepArray dx dt u = advanceUniformBurgers dx dt u (fun i => (u[i], u[i])) := by
  unfold eulerStepArray advanceUniformBurgers gatheredStep
  congr 1
  funext i
  rw [gatherTracePairs]
  rfl

theorem musclEulerStepArray_eqGeneric (dx dt : α) (u : Array α) :
    musclEulerStepArray dx dt u =
      advanceUniformBurgers dx dt u (fun i => (faceMinus u i, facePlus u i)) := by
  unfold musclEulerStepArray advanceUniformBurgers gatheredStep
  congr 1
  funext i
  rw [gatherTracePairs]

theorem limiterEulerStepArray_eqGeneric [ScalarSign α] (limiter : Limiter) (dx dt : α) (u : Array α) :
    limiterEulerStepArray limiter dx dt u =
      advanceUniformBurgers dx dt u (fun i => (limFaceMinus limiter u i, limFacePlus limiter u i)) := by
  unfold limiterEulerStepArray advanceUniformBurgers gatheredStep
  congr 1
  funext i
  rw [gatherTracePairs]

/-- Graded limited Burgers keeps division by two in the transfer and weights the signed residual by dt/w. -/
def advanceGradedBurgers (dt : α) (w u : Array α)
    (traces : Fin u.size → α × α) : Array α :=
  gatheredStep (· - ·) Scalar.rusanov u traces
    (fun i residual => u[i] - dt / widthAt w i.val * residual)

theorem nuLimiterEulerStepArray_eqGeneric [ScalarSign α] (limiter : Limiter) (dt : α)
    (w u : Array α) :
    nuLimiterEulerStepArray limiter dt w u =
      advanceGradedBurgers dt w u
        (fun i => (nuRightState limiter w u (prevIdx i), nuLeftState limiter w u i)) := by
  unfold nuLimiterEulerStepArray advanceGradedBurgers gatheredStep
  congr 1
  funext i
  rw [gatherTracePairs]
  simp only [nuFaceFlux, previousOfNext]

theorem burgersWenoStep_eqGeneric [∀ n, OfNat α n] (epsilon dt : α) (w u : Array α) :
    burgersWenoStep epsilon dt w u =
      advanceGather burgers Scalar.half dt u (fun i => widthAt w i.val)
        (wenoCell epsilon (fun i => widthAt w i.val) (fun i => u[i])) :=
  reconstructedStep_eqGeneric _ _ _ _ _ _

end CFDLean.Exec.FV1D.Compatibility
