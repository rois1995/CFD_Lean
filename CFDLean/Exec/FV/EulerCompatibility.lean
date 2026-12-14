import CFDLean.Exec.FV.SpatialCompatibility
import CFDLean.Exec.FV.Instances.Euler
import CFDLean.Exec.FV.TimeCompatibility

namespace CFDLean.Exec.FV1D.Compatibility

open FV

variable {α : Type}

private theorem triple_eta (q : EulerState α) : triple (q 0) (q 1) (q 2) = q := by
  funext k
  refine Fin.cases rfl (fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun i => Fin.elim0 i) j) i) k

variable [Scalar α] [∀ n, OfNat α n]

def eulerProfileModel (gamma : α) (sqrt : α → α) (valid : EulerState α → Bool) :
    FV.Model α α (EulerState α) :=
  unitModel (FV1D.euler 1 Scalar.two gamma Scalar.abs sqrt Scalar.max) (fun _ => 0) valid

private def eulerScalarReconstruction (scheme : EulerReconstruction) (epsilon : α)
    (w : Array α) (u : Array (EulerState α)) (one : α) :
    ScalarReconstruction (Periodic1D.mesh (fun i : Fin u.size => widthAt w i.val) one) :=
  match scheme with
  | .minmod => Internal.muscl1D (width := fun i : Fin u.size => widthAt w i.val) (unitArea := one) .fv1d Scalar.minmod
  | .weno => Periodic1D.wenoJS5 (width := fun i : Fin u.size => widthAt w i.val) (unitArea := one) epsilon

private theorem liftEulerPair (u : Array (EulerState α)) (width : Fin u.size → α)
    (gamma : α) (sqrt : α → α) (valid : EulerState α → Bool) (i : Fin u.size) (side : Bool)
    (reconstruct : ScalarReconstruction (Periodic1D.mesh width (1 : α)))
    (pair : Fin 3 → α × α)
    (h : ∀ (k : Fin 3) (right : Bool), reconstruct (fun j => u[j] k) i (i, right) =
      if right then (pair k).2 else (pair k).1) :
    let mesh := Periodic1D.mesh width (1 : α)
    lift (m := mesh) (eulerProfileModel gamma sqrt valid) (conservedComponents α 3)
      reconstruct (fun j => #[j]) (Periodic1D.cellIndex width 1)
      (Periodic1D.incidenceIndex width 1) (fun j => u[j]) (i, side) =
      let selected := selectEulerPair valid u[i] (triple (pair 0).1 (pair 1).1 (pair 2).1)
        (triple (pair 0).2 (pair 1).2 (pair 2).2)
      if side then selected.2 else selected.1 := by
  dsimp only
  rw [Periodic1D.lift_pair width (1 : α)]
  · let left (k : Fin 3) := (pair k).1
    let right (k : Fin 3) := (pair k).2
    have leftRaw : (fun k : Fin 3 => reconstruct (fun j => u[j] k) i (i, false)) = left :=
      funext fun k => h k false
    have rightRaw : (fun k : Fin 3 => reconstruct (fun j => u[j] k) i (i, true)) = right :=
      funext fun k => h k true
    have sideRaw : (fun k : Fin 3 => reconstruct (fun j => u[j] k) i (i, side)) =
        if side then right else left := by
      cases side <;> assumption
    change (if valid (fun k => reconstruct (fun j => u[j] k) i (i, false)) &&
                valid (fun k => reconstruct (fun j => u[j] k) i (i, true))
        then (fun k => reconstruct (fun j => u[j] k) i (i, side)) else u[i]) =
      if side then (selectEulerPair valid u[i] (triple (left 0) (left 1) (left 2))
          (triple (right 0) (right 1) (right 2))).2
      else (selectEulerPair valid u[i] (triple (left 0) (left 1) (left 2))
          (triple (right 0) (right 1) (right 2))).1
    rw [sideRaw, leftRaw, rightRaw, triple_eta left, triple_eta right]
    unfold selectEulerPair
    cases side <;> cases valid left <;> cases valid right <;> rfl
  · rfl

theorem eulerCell_eqLift (scheme : EulerReconstruction) (epsilon : α) (w : Array α)
    (u : Array (EulerState α)) (gamma : α) (sqrt : α → α) (valid : EulerState α → Bool) (i : Fin u.size)
    (side : Bool) :
    let width (j : Fin u.size) := widthAt w j.val
    let mesh := Periodic1D.mesh width (1 : α)
    lift (m := mesh) (eulerProfileModel gamma sqrt valid) (conservedComponents α 3)
      (eulerScalarReconstruction scheme epsilon w u 1) (fun j => #[j]) (Periodic1D.cellIndex width 1)
      (Periodic1D.incidenceIndex width 1) (fun j => u[j]) (i, side) =
      let pair := eulerCell scheme epsilon valid w u i
      if side then pair.2 else pair.1 := by
  apply liftEulerPair u (fun j => widthAt w j.val) gamma sqrt valid i side _ (eulerComponent scheme epsilon w u i)
  intro k right
  cases scheme <;> cases right <;> rfl

theorem eulerCell_eqSelectedReconstruction (scheme : EulerReconstruction) (epsilon : α) (w : Array α)
    (u : Array (EulerState α)) (gamma : α) (sqrt : α → α) (valid : EulerState α → Bool) (i : Fin u.size)
    (side : Bool) :
    let width (j : Fin u.size) := widthAt w j.val
    let mesh := Periodic1D.mesh width (1 : α)
    let reconstruct : ScalarReconstruction mesh := match scheme with
      | .minmod => Internal.muscl1D (width := width) (unitArea := 1) .fv1d Scalar.minmod
      | .weno => Periodic1D.wenoJS5 (width := width) (unitArea := 1) epsilon
    lift (m := mesh) (eulerProfileModel gamma sqrt valid) (conservedComponents α 3)
      reconstruct (fun j => #[j]) (Periodic1D.cellIndex width 1)
      (Periodic1D.incidenceIndex width 1) (fun j => u[j]) (i, side) =
      let pair := eulerCell scheme epsilon valid w u i
      if side then pair.2 else pair.1 :=
  eulerCell_eqLift scheme epsilon w u gamma sqrt valid i side

def eulerProfileStep (scheme : EulerReconstruction) (epsilon gamma : α) (sqrt : α → α)
    (valid : EulerState α → Bool) (dt : α) (w : Array α) (u : Array (EulerState α)) : Array (EulerState α) :=
  Array.ofFn (Internal.periodicStep .fv1d (fun i : Fin u.size => widthAt w i.val) 1
    (eulerProfileModel gamma sqrt valid) (conservedComponents α 3)
    (eulerScalarReconstruction scheme epsilon w u 1) (fun i => #[i]) Scalar.half 0 dt (fun i => u[i]))

theorem eulerReconstructedStep_eqProfile (scheme : EulerReconstruction) (epsilon gamma : α) (sqrt : α → α)
    (valid : EulerState α → Bool) (dt : α) (w : Array α) (u : Array (EulerState α)) :
    reconstructedStep (euler 1 Scalar.two gamma Scalar.abs sqrt Scalar.max) Scalar.half dt w u
      (eulerCell scheme epsilon valid w u) =
    eulerProfileStep scheme epsilon gamma sqrt valid dt w u := by
  unfold eulerProfileStep eulerProfileModel
  rw [reconstructedStep_eqGeneric]
  apply advanceGather_eq_profile (stencil := fun i => #[i])
  exact eulerCell_eqLift scheme epsilon w u gamma sqrt valid

def eulerFirstOrderProfile {n : Nat} (width : Fin n → α) (gamma : α) (sqrt : α → α)
    (valid : EulerState α → Bool) (dt : α) (u : Fin n → EulerState α) : Array (EulerState α) :=
  Array.ofFn (Internal.periodicStep .fv1d width 1 (eulerProfileModel gamma sqrt valid)
    (conservedComponents α 3) FV.firstOrder (fun i => #[i]) Scalar.half 0 dt u)

theorem eulerFirstOrderGather_eqProfile (gamma : α) (sqrt : α → α) (valid : EulerState α → Bool)
    (dt : α) (u : Array (EulerState α)) (width : Fin u.size → α) :
    advanceGather (euler 1 Scalar.two gamma Scalar.abs sqrt Scalar.max) Scalar.half dt u width
      (fun i => (u[i], u[i])) =
    eulerFirstOrderProfile width gamma sqrt valid dt (fun i => u[i]) := by
  unfold eulerFirstOrderProfile eulerProfileModel
  apply advanceGather_eq_profile (stencil := fun i => #[i])
  intro i side
  refine (Periodic1D.lift_pair width (1 : α)
    (unitModel (euler 1 Scalar.two gamma Scalar.abs sqrt Scalar.max) (fun _ => 0) valid)
    (conservedComponents α 3) FV.firstOrder (fun j => #[j]) (fun j => u[j]) i side rfl).trans ?_
  simp [FV.firstOrder, conservedComponents, unitModel]


section Limited

variable [ScalarSign α]

private def eulerMUSCLReconstruction (limiter : Limiter) (w : Array α) (u : Array (EulerState α)) :
    ScalarReconstruction (Periodic1D.mesh (fun i : Fin u.size => @widthAt α Scalar.toZero w i.val) (1 : α)) :=
  Internal.muscl1D (width := fun i : Fin u.size => @widthAt α Scalar.toZero w i.val) (unitArea := (1 : α))
    .fv1d (limiterSlope limiter)

theorem eulerMusclCell_eqLift (limiter : Limiter) (w : Array α) (u : Array (EulerState α))
    (gamma : α) (sqrt : α → α) (valid : EulerState α → Bool) (i : Fin u.size) (side : Bool) :
    let width (j : Fin u.size) := @widthAt α Scalar.toZero w j.val
    let mesh := Periodic1D.mesh width (1 : α)
    lift (m := mesh) (eulerProfileModel gamma sqrt valid) (conservedComponents α 3)
      (eulerMUSCLReconstruction limiter w u) (fun j => #[j]) (Periodic1D.cellIndex width 1)
      (Periodic1D.incidenceIndex width 1) (fun j => u[j]) (i, side) =
      let pair := eulerMusclCell limiter valid w u i
      if side then pair.2 else pair.1 := by
  rw [eulerMusclCell_eq]
  let legacyPair (k : Fin 3) : α × α :=
    let values := u.map (fun q => q k)
    let cell : Fin values.size := Fin.cast Array.size_map.symm i
    let slope := limiterSlope limiter (nuBackDiff w values cell) (nuFwdDiff w values cell) / Scalar.two
    (values[cell] - slope, values[cell] + slope)
  apply liftEulerPair u (fun j => @widthAt α Scalar.toZero w j.val) gamma sqrt valid i side _ legacyPair
  intro k right
  cases right <;> simp [legacyPair, eulerMUSCLReconstruction, Internal.muscl1D,
    Internal.ArithmeticProfile.unscaledDifferences, nuBackDiff, nuFwdDiff, prevIdx, nextIdx, Fin.getElem_fin]
  all_goals rfl

def eulerMUSCLProfile (limiter : Limiter) (gamma : α) (sqrt : α → α)
    (valid : EulerState α → Bool) (dt : α) (w : Array α) (u : Array (EulerState α)) : Array (EulerState α) :=
  Array.ofFn (Internal.periodicStep .fv1d (fun i : Fin u.size => @widthAt α Scalar.toZero w i.val) 1
    (eulerProfileModel gamma sqrt valid) (conservedComponents α 3)
    (eulerMUSCLReconstruction limiter w u) (fun i => #[i]) Scalar.half 0 dt (fun i => u[i]))

theorem eulerMusclStep_eqGeneric (limiter : Limiter) (gamma : α) (sqrt : α → α)
    (valid : EulerState α → Bool) (dt : α) (w : Array α) (u : Array (EulerState α)) :
    eulerMusclStep limiter gamma sqrt valid dt w u =
    eulerMUSCLProfile limiter gamma sqrt valid dt w u := by
  rw [eulerMusclStep_eq_reconstructedStep]
  unfold eulerMUSCLProfile eulerProfileModel
  rw [@reconstructedStep_eqGeneric α (EulerState α) _ _ Scalar.toZero]
  apply advanceGather_eq_profile (stencil := fun i => #[i])
  exact eulerMusclCell_eqLift limiter w u gamma sqrt valid

def eulerProfileForward (r : ReconstructionOption α) (mesh : MeshOption α)
    (gamma : α) (sqrt : α → α) (valid : EulerState α → Bool) (dt : α)
    (u : Array (EulerState α)) : Array (EulerState α) :=
  let w := mesh.toWidths u.size
  match r with
  | .firstOrder =>
    let width (i : Fin u.size) := match mesh with
      | .uniform dx => dx
      | .explicit widths => widthAt widths i.val
    eulerFirstOrderProfile width gamma sqrt valid dt (fun i => u[i])
  | .muscl .minmod => eulerProfileStep .minmod 0 gamma sqrt valid dt w u
  | .muscl limiter => eulerMUSCLProfile limiter gamma sqrt valid dt w u
  | .wenoJS5 epsilon => eulerProfileStep .weno epsilon gamma sqrt valid dt w u

theorem eulerForwardEuler_eqGeneric (r : ReconstructionOption α) (mesh : MeshOption α)
    (gamma : α) (sqrt : α → α) (valid : EulerState α → Bool) (dt : α)
    (u : Array (EulerState α)) :
    eulerForwardEuler r mesh gamma sqrt valid dt u =
      eulerProfileForward r mesh gamma sqrt valid dt u := by
  cases r with
  | firstOrder =>
    cases mesh <;> simp only [eulerForwardEuler, eulerProfileForward, firstOrderArray_eq_advanceGather,
      nonuniformStepArray_eqGeneric]
    all_goals exact eulerFirstOrderGather_eqProfile gamma sqrt valid dt u _
  | muscl limiter =>
    cases limiter <;> simp only [eulerForwardEuler, eulerProfileForward, eulerMusclStep_eqGeneric]
    exact eulerReconstructedStep_eqProfile .minmod 0 gamma sqrt valid dt _ u
  | wenoJS5 epsilon =>
    exact eulerReconstructedStep_eqProfile .weno epsilon gamma sqrt valid dt _ u

def eulerProfileStepWithTime (r : ReconstructionOption α) (method : TimeIntegrator) (mesh : MeshOption α)
    (gamma : α) (sqrt : α → α) (valid : EulerState α → Bool) (dt : α)
    (u : Array (EulerState α)) : Array (EulerState α) :=
  runLegacySchedule method (eulerProfileForward r mesh gamma sqrt valid dt) eulerBlend u

theorem eulerStep_eqGeneric (r : ReconstructionOption α) (method : TimeIntegrator) (mesh : MeshOption α)
    (gamma : α) (sqrt : α → α) (valid : EulerState α → Bool) (dt : α)
    (u : Array (EulerState α)) :
    eulerStep r method mesh gamma sqrt valid dt u =
      eulerProfileStepWithTime r method mesh gamma sqrt valid dt u := by
  have forward := funext (eulerForwardEuler_eqGeneric r mesh gamma sqrt valid dt)
  cases method
  · exact eulerForwardEuler_eqGeneric r mesh gamma sqrt valid dt u
  · change eulerSsprk2Step r mesh gamma sqrt valid dt u = _
    rw [eulerSsprk2Step_eqTableau, forward]
    rfl
  · change eulerSsprk3Step r mesh gamma sqrt valid dt u = _
    rw [eulerSsprk3Step_eqTableau, forward]
    rfl

end Limited

end CFDLean.Exec.FV1D.Compatibility
