import CFDLean.Exec.FV.Reconstruction1D
import CFDLean.Exec.FV.TimeCompatibility
import CFDLean.Exec.FV.Instances.Burgers
import Init.Omega

/-! The 1D gather realization and the arithmetic expressions required by the legacy FE kernels. -/

namespace CFDLean.Exec.FV1D.Compatibility

variable {α S : Type}

theorem nextOfPrevious {n : Nat} (i : Fin n) : nextIdx (prevIdx i) = i := by
  apply Fin.ext
  have inRange := i.isLt
  simp only [nextIdx, prevIdx]
  rw [Nat.mod_add_mod, show i.val + n - 1 + 1 = i.val + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt inRange]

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

open FV

def unitModel (model : FV1D.Model α S) (zero : S) (valid : S → Bool) : FV.Model α α S where
  zero := zero
  add := model.add
  sub := model.sub
  scale := model.scale
  flux := fun _ => model.flux
  speed := fun _ => model.speed
  admissible := fun u => valid u = true
  testAdmissible := valid

/-- Preserve the unit-face flux and speed expressions used by the one-dimensional profiles. -/
def legacyBurgers : FV.Model α α α :=
  let model : FV.Model α α α := FV.Instances.burgers
  { model with
    flux := fun _ => Scalar.burgersFlux
    speed := fun _ l r => Scalar.max (Scalar.abs l) (Scalar.abs r)
    admissible := fun _ => (true : Bool) = true }

theorem advanceGather_eq_profile (model : FV1D.Model α S) (zero : S) (valid : S → Bool)
    (half one dt : α) (u : Array S) (width : Fin u.size → α)
    (coordinates : Components α S) (reconstruct : ScalarReconstruction (Periodic1D.mesh width one))
    (stencil : Fin u.size → Array (Fin u.size)) (traces : Fin u.size → S × S)
    (hTrace : ∀ (i : Fin u.size) (side : Bool),
      lift (m := Periodic1D.mesh width one) (unitModel model zero valid) coordinates reconstruct stencil
        (Periodic1D.cellIndex width one) (Periodic1D.incidenceIndex width one) (fun j => u[j]) (i, side) =
        if side then (traces i).2 else (traces i).1) :
    advanceGather model half dt u width traces =
      Array.ofFn (Internal.periodicStep .fv1d width one (unitModel model zero valid) coordinates
        reconstruct stencil half 0 dt (fun j => u[j])) := by
  unfold advanceGather gatheredStep
  apply congrArg (Array.ofFn (n := u.size))
  funext i
  rw [gatherTracePairs]
  simp only [Internal.periodicStep, Internal.periodicOperator, Internal.advanceProfile, advanceFV, fvOperator, Internal.fvResidualProfile,
    Internal.assemble, Periodic1D.gather_apply, transfers, facePair]
  rw [hTrace, hTrace, hTrace, hTrace, nextOfPrevious]
  rfl

private theorem legacyRusanov (profile : Internal.ArithmeticProfile) (h : profile.divideCentral = true)
    (one half left right : α) :
    Internal.rusanovProfile profile legacyBurgers (scalarComponents α) half one left right =
    Scalar.rusanov left right := by
  unfold Internal.rusanovProfile
  simp only [h, ite_true]
  rfl

private theorem liftedScalar {n : Nat} (width : Fin n → α) (one : α)
    (reconstruct : ScalarReconstruction (Periodic1D.mesh width one)) (u : Fin n → α)
    (stencil : Fin n → Array (Fin n)) (i : Fin n × Bool) :
    lift (m := Periodic1D.mesh width one) legacyBurgers (scalarComponents α) reconstruct stencil
      (Periodic1D.cellIndex width one) (Periodic1D.incidenceIndex width one) u i =
    reconstruct u i.1 i :=
  lift_scalar _ _ _ _ _ _ _ rfl rfl

private theorem uniformStep {n : Nat} (dx one half time dt : α) (u : Fin n → α)
    (reconstruct : ScalarReconstruction (Periodic1D.mesh (fun _ : Fin n => dx) one))
    (stencil : Fin n → Array (Fin n)) (i : Fin n) :
    Internal.periodicStep .uniformBurgers (fun _ => dx) one legacyBurgers (scalarComponents α)
      reconstruct stencil half time dt u i =
    u i + dt * (-(Scalar.rusanov (reconstruct u i (i, true)) (reconstruct u (nextIdx i) (nextIdx i, false)) -
      Scalar.rusanov (reconstruct u (prevIdx i) (prevIdx i, true))
        (reconstruct u (nextIdx (prevIdx i)) (nextIdx (prevIdx i), false))) / dx) := by
  simp only [Internal.periodicStep, Internal.periodicOperator, Internal.advanceProfile, fvOperator,
    Internal.fvResidualProfile, Internal.assemble, Periodic1D.gather_apply, transfers, facePair]
  rw [liftedScalar, liftedScalar, liftedScalar, liftedScalar]
  rw [legacyRusanov _ rfl, legacyRusanov _ rfl]
  rfl


def uniformBurgersFirstOrder (dx dt : α) (u : Array α) : Array α :=
  Array.ofFn (Internal.periodicStep .uniformBurgers (fun _ : Fin u.size => dx) 0 legacyBurgers
    (scalarComponents α) FV.firstOrder (fun i => #[i]) Scalar.half 0 dt (fun i => u[i]))

theorem uniformBurgersFirstOrder_apply (dx dt : α) (u : Array α) (i : Fin u.size) :
    (uniformBurgersFirstOrder dx dt u)[i.val]'(by simp [uniformBurgersFirstOrder]) =
      u[i] + dt * (-(Scalar.rusanov u[i] u[nextIdx i] -
        Scalar.rusanov u[prevIdx i] u[i]) / dx) := by
  simp only [uniformBurgersFirstOrder, Array.getElem_ofFn]
  rw [uniformStep, nextOfPrevious]
  rfl

def uniformBurgersMUSCL (limit : α → α → α) (dx dt : α) (u : Array α) : Array α :=
  Array.ofFn (Internal.periodicStep .uniformBurgers (fun _ : Fin u.size => dx) 0 legacyBurgers
    (scalarComponents α) (Internal.muscl1D .uniformBurgers limit)
    (fun i => #[prevIdx i, i, nextIdx i]) Scalar.half 0 dt (fun i => u[i]))

theorem eulerStepArray_eqGeneric (dx dt : α) (u : Array α) :
    eulerStepArray dx dt u = uniformBurgersFirstOrder dx dt u := by
  unfold eulerStepArray uniformBurgersFirstOrder
  congr 1
  funext i
  rw [uniformStep, nextOfPrevious]
  rfl

theorem musclEulerStepArray_eqGeneric (dx dt : α) (u : Array α) :
    musclEulerStepArray dx dt u = uniformBurgersMUSCL Scalar.minmod dx dt u := by
  unfold musclEulerStepArray uniformBurgersMUSCL
  congr 1
  funext i
  rw [uniformStep, nextOfPrevious]
  rfl

theorem limiterEulerStepArray_eqGeneric [ScalarSign α] (limiter : Limiter) (dx dt : α) (u : Array α) :
    limiterEulerStepArray limiter dx dt u = uniformBurgersMUSCL (limiterSlope limiter) dx dt u := by
  unfold limiterEulerStepArray uniformBurgersMUSCL
  congr 1
  funext i
  rw [uniformStep, nextOfPrevious]
  rfl

private theorem gradedStep {n : Nat} (width : Fin n → α) (one half time dt : α) (u : Fin n → α)
    (reconstruct : ScalarReconstruction (Periodic1D.mesh width one))
    (stencil : Fin n → Array (Fin n)) (i : Fin n) :
    Internal.periodicStep .gradedBurgersMUSCL width one legacyBurgers (scalarComponents α)
      reconstruct stencil half time dt u i =
    u i - dt / width i * (Scalar.rusanov (reconstruct u i (i, true)) (reconstruct u (nextIdx i) (nextIdx i, false)) -
      Scalar.rusanov (reconstruct u (prevIdx i) (prevIdx i, true))
        (reconstruct u (nextIdx (prevIdx i)) (nextIdx (prevIdx i), false))) := by
  simp only [Internal.periodicStep, Internal.periodicOperator, Internal.advanceProfile, advanceFV, fvOperator,
    Internal.fvResidualProfile, Internal.assemble, Periodic1D.gather_apply, transfers, facePair]
  rw [liftedScalar, liftedScalar, liftedScalar, liftedScalar]
  rw [legacyRusanov _ rfl, legacyRusanov _ rfl]
  rfl

def gradedBurgersMUSCL (limit : α → α → α) (dt : α) (w u : Array α) : Array α :=
  Array.ofFn (Internal.periodicStep .gradedBurgersMUSCL (fun i : Fin u.size => widthAt w i.val) 0 legacyBurgers
    (scalarComponents α) (Internal.muscl1D .gradedBurgersMUSCL limit)
    (fun i => #[prevIdx i, i, nextIdx i]) Scalar.half 0 dt (fun i => u[i]))

theorem nuLimiterEulerStepArray_eqGeneric [ScalarSign α] (limiter : Limiter) (dt : α)
    (w u : Array α) :
    nuLimiterEulerStepArray limiter dt w u = gradedBurgersMUSCL (limiterSlope limiter) dt w u := by
  unfold nuLimiterEulerStepArray gradedBurgersMUSCL
  congr 1
  funext i
  rw [gradedStep, nextOfPrevious]
  simp only [nuFaceFlux, nuLeftState, nuRightState, nextOfPrevious]
  rfl

def burgersWenoProfile [∀ n, OfNat α n] (epsilon dt : α) (w u : Array α) : Array α :=
  Array.ofFn (Internal.periodicStep .fv1d (fun i : Fin u.size => widthAt w i.val) 1
    legacyBurgers (scalarComponents α) (Periodic1D.wenoJS5 epsilon)
    (fun i => #[i]) Scalar.half 0 dt (fun i => u[i]))

theorem burgersWenoStep_eqGeneric [∀ n, OfNat α n] (epsilon dt : α) (w u : Array α) :
    burgersWenoStep epsilon dt w u = burgersWenoProfile epsilon dt w u := by
  unfold burgersWenoStep burgersWenoProfile
  rw [reconstructedStep_eqGeneric]
  apply advanceGather_eq_profile (stencil := fun i => #[i])
  intro i side
  rw [lift_scalar _ _ _ _ _ _ _ rfl rfl]
  cases side <;> rfl

def burgersFirstOrderProfile (widthZero one dt : α) (w u : Array α) : Array α :=
  Array.ofFn (Internal.periodicStep .fv1d (fun i : Fin u.size => @widthAt α ⟨widthZero⟩ w i.val) one
    legacyBurgers (scalarComponents α) FV.firstOrder
    (fun i => #[i]) Scalar.half 0 dt (fun i => u[i]))

theorem burgersNonuniformEuler_eqGeneric [Zero α] (one dt : α) (w u : Array α) :
    nonuniformStepArray burgers Scalar.half dt w u = burgersFirstOrderProfile 0 one dt w u := by
  unfold burgersFirstOrderProfile
  rw [nonuniformStepArray_eqGeneric]
  apply advanceGather_eq_profile (stencil := fun i => #[i])
  intro i side
  rw [lift_scalar _ _ _ _ _ _ _ rfl rfl]
  cases side <;> rfl

def burgersProfileStep [ScalarSign α] [∀ n, OfNat α n] (r : ReconstructionOption α)
    (method : TimeIntegrator) (mesh : MeshOption α) (dt : α) (u : Array α) : Array α :=
  let step := match r, mesh with
    | .firstOrder, .uniform dx => uniformBurgersFirstOrder dx dt
    | .firstOrder, .explicit widths =>
      let widthZero := match method with
        | .forwardEuler => (0 : α)
        | .ssprk2 | .ssprk3 => @Zero.zero α Scalar.toZero
      burgersFirstOrderProfile widthZero 1 dt widths
    | .muscl limiter, .uniform dx => uniformBurgersMUSCL (limiterSlope limiter) dx dt
    | .muscl limiter, .explicit widths => gradedBurgersMUSCL (limiterSlope limiter) dt widths
    | .wenoJS5 epsilon, _ => burgersWenoProfile epsilon dt (mesh.toWidths u.size)
  runLegacySchedule method step axpby u

theorem burgersStep_eqGeneric [ScalarSign α] [∀ n, OfNat α n] (r : ReconstructionOption α)
    (method : TimeIntegrator) (mesh : MeshOption α) (dt : α) (u : Array α) :
    burgersStep r method mesh dt u = burgersProfileStep r method mesh dt u := by
  cases r <;> cases mesh <;> cases method <;>
    simp only [burgersStep, burgersProfileStep, runLegacySchedule, eulerStepArray_eqGeneric,
      limiterEulerStepArray_eqGeneric, nuLimiterEulerStepArray_eqGeneric,
      burgersWenoStep_eqGeneric, ssprk2StepArray_eqTableau, ssprk3StepArray_eqTableau,
      burgersNonuniformSsprk2_eqTableau, burgersNonuniformSsprk3_eqTableau, limiterSsprk2StepArray_eqTableau,
      limiterSsprk3StepArray_eqTableau, nuLimiterSsprk2StepArray_eqTableau, nuLimiterSsprk3StepArray_eqTableau,
      burgersWenoSsprk2_eqTableau, burgersWenoSsprk3_eqTableau, runAutonomous_fe]
  case firstOrder.explicit.forwardEuler =>
    exact @burgersNonuniformEuler_eqGeneric α _ Zero.ofOfNat0 1 _ _ _
  all_goals
    congr 1
    try rfl
    funext v
    first
    | exact eulerStepArray_eqGeneric _ _ _
    | exact @burgersNonuniformEuler_eqGeneric α _ Scalar.toZero 1 _ _ _
    | exact limiterEulerStepArray_eqGeneric _ _ _ _
    | exact nuLimiterEulerStepArray_eqGeneric _ _ _ _
    | exact burgersWenoStep_eqGeneric _ _ _ _

end CFDLean.Exec.FV1D.Compatibility
