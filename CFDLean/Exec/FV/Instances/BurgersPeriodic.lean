import CFDLean.Exec.FV.IndexedPeriodicFE
import CFDLean.Exec.FV.TimeCompatibility
import CFDLean.Exec.FV.Instances.Burgers
import Init.Omega

/-! Shared uniform periodic Burgers finite-volume step and autonomous time update. -/

namespace CFDLean.Exec.FV1D.Compatibility

open FV

variable {α : Type} [Scalar α]

/-- Preserve the unit-face flux and speed expressions used by the one-dimensional profiles. -/
def legacyBurgers : FV.Model α α α :=
  let model : FV.Model α α α := FV.Instances.burgers
  { model with
    flux := fun _ => Scalar.burgersFlux
    speed := fun _ l r => Scalar.max (Scalar.abs l) (Scalar.abs r)
    admissible := fun _ => (true : Bool) = true }

def uniformBurgersFirstOrder (dx dt : α) (u : Array α) : Array α :=
  Array.ofFn (Internal.periodicStep .uniformBurgers (fun _ : Fin u.size => dx) 0 legacyBurgers
    (scalarComponents α) FV.firstOrder (fun i => #[i]) Scalar.half 0 dt (fun i => u[i]))

private def uniformBurgersFirstOrderIndexed (dx dt : α) (u : Array α) : Array α :=
  FV.Periodic1D.advanceIndexedArray .uniformBurgers (fun _ : Fin u.size => dx) 0 legacyBurgers
    (scalarComponents α) FV.firstOrder (fun i => #[i]) Scalar.half 0 dt (fun i => u[i])

/-- Materialize each transfer once in native code while retaining the reference equation in proofs. -/
@[csimp] theorem uniformBurgersFirstOrder_compiled :
    @uniformBurgersFirstOrder = @uniformBurgersFirstOrderIndexed := by
  funext α inst dx dt u
  unfold uniformBurgersFirstOrder uniformBurgersFirstOrderIndexed
  rw [FV.Periodic1D.advanceIndexedArray_eq]

theorem nextOfPrevious {n : Nat} (i : Fin n) : nextIdx (prevIdx i) = i := by
  apply Fin.ext
  have inRange := i.isLt
  simp only [nextIdx, prevIdx]
  rw [Nat.mod_add_mod, show i.val + n - 1 + 1 = i.val + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt inRange]

theorem unitBurgersTransfer_eq (profile : Internal.ArithmeticProfile) (h : profile.divideCentral = true)
    (one half left right : α) :
    Internal.rusanovProfile profile legacyBurgers (scalarComponents α) half one left right =
    Scalar.rusanov left right := by
  unfold Internal.rusanovProfile
  simp only [h, ite_true]
  rfl

theorem liftUnitBurgersScalar {n : Nat} (width : Fin n → α) (one : α)
    (reconstruct : ScalarReconstruction (Periodic1D.mesh width one)) (u : Fin n → α)
    (stencil : Fin n → Array (Fin n)) (i : Fin n × Bool) :
    lift (m := Periodic1D.mesh width one) legacyBurgers (scalarComponents α) reconstruct stencil
      (Periodic1D.cellIndex width one) (Periodic1D.incidenceIndex width one) u i =
    reconstruct u i.1 i :=
  lift_scalar _ _ _ _ _ _ _ rfl rfl

theorem uniformBurgersCell_eq {n : Nat} (dx one half time dt : α) (u : Fin n → α)
    (reconstruct : ScalarReconstruction (Periodic1D.mesh (fun _ : Fin n => dx) one))
    (stencil : Fin n → Array (Fin n)) (i : Fin n) :
    Internal.periodicStep .uniformBurgers (fun _ => dx) one legacyBurgers (scalarComponents α)
      reconstruct stencil half time dt u i =
    u i + dt * (-(Scalar.rusanov (reconstruct u i (i, true)) (reconstruct u (nextIdx i) (nextIdx i, false)) -
      Scalar.rusanov (reconstruct u (prevIdx i) (prevIdx i, true))
        (reconstruct u (nextIdx (prevIdx i)) (nextIdx (prevIdx i), false))) / dx) := by
  simp only [Internal.periodicStep, Internal.periodicOperator, Internal.advanceProfile, fvOperator,
    Internal.fvResidualProfile, Internal.assemble, Periodic1D.gather_apply, transfers, facePair]
  rw [liftUnitBurgersScalar, liftUnitBurgersScalar, liftUnitBurgersScalar, liftUnitBurgersScalar]
  rw [unitBurgersTransfer_eq _ rfl, unitBurgersTransfer_eq _ rfl]
  rfl


theorem uniformBurgersFirstOrder_apply (dx dt : α) (u : Array α) (i : Fin u.size) :
    (uniformBurgersFirstOrder dx dt u)[i.val]'(by simp [uniformBurgersFirstOrder]) =
      u[i] + dt * (-(Scalar.rusanov u[i] u[nextIdx i] -
        Scalar.rusanov u[prevIdx i] u[i]) / dx) := by
  simp only [uniformBurgersFirstOrder, Array.getElem_ofFn]
  rw [uniformBurgersCell_eq, nextOfPrevious]
  rfl

@[simp] theorem uniformBurgersFirstOrder_size (dx dt : α) (u : Array α) :
    (uniformBurgersFirstOrder dx dt u).size = u.size := Array.size_ofFn

/-- Use the same uniform first-order spatial operator in every autonomous stage. -/
def uniformBurgersSchedule (method : TimeIntegrator) (dx dt : α) (a : Array α) : Array α :=
  runLegacySchedule method (uniformBurgersFirstOrder dx dt) axpby a

@[simp] theorem uniformBurgersSchedule_size (method : TimeIntegrator)
    (dx dt : α) (a : Array α) : (uniformBurgersSchedule method dx dt a).size = a.size := by
  let step := uniformBurgersFirstOrder dx dt
  have stepSize (u : Array α) : (step u).size = u.size := by simp [step, uniformBurgersFirstOrder]
  cases method
  · exact stepSize _
  · change (axpby Scalar.half a Scalar.half (step (step a))).size = a.size
    simp [axpby, stepSize]
  · change (axpby Scalar.third a Scalar.twoThirds
      (step (axpby Scalar.threeQuarters a Scalar.quarter (step (step a))))).size = a.size
    simp [axpby, stepSize]

end CFDLean.Exec.FV1D.Compatibility
