import CFDLean.Exec.EulerReconstruction

/-! Executable Euler MUSCL and Burgers SSP kernels for the frozen FV1D-U
contract. The Euler step uses the physical Euler model fixed by the freeze. -/

namespace CFDLean.Exec

open Scalar

variable {α : Type} [Scalar α]

/-- SSPRK2 on a graded periodic mesh using the shared first-order Burgers step. -/
def burgersNonuniformSsprk2 (dt : α) (w u : Array α) : Array α :=
  let step := FV1D.nonuniformStepArray FV1D.burgers half dt w
  axpby half u half (step (step u))

/-- SSPRK3 on a graded periodic mesh using the shared first-order Burgers step. -/
def burgersNonuniformSsprk3 (dt : α) (w u : Array α) : Array α :=
  let step := FV1D.nonuniformStepArray FV1D.burgers half dt w
  axpby third u twoThirds (step (axpby threeQuarters u quarter (step (step u))))

/-- SSPRK2 using graded WENO reconstruction at each Forward Euler input. -/
def burgersWenoSsprk2 [∀ n, OfNat α n] (ε dt : α) (w u : Array α) : Array α :=
  let step := burgersWenoStep ε dt w
  axpby half u half (step (step u))

namespace FV1D

variable [ScalarSign α]

private def eulerMusclComponent {n : Nat} (L : Limiter) (w : Array α) (v : Vector α n)
    (i : Fin n) : α × α :=
  let j := Fin.cast v.size_toArray.symm i
  let halfSlope := limiterSlope L (nuBackDiff w v.toArray j) (nuFwdDiff w v.toArray j) / two
  (v[i] - halfSlope, v[i] + halfSlope)

private def eulerColumn (u : Array (EulerState α)) (k : Fin 3) : Vector α u.size :=
  ⟨u.map (fun q => q k), Array.size_map⟩

private def eulerMusclFromColumns (L : Limiter) (valid : EulerState α → Bool) (w : Array α)
    (u : Array (EulerState α)) (density momentum energy : Vector α u.size)
    (i : Fin u.size) : EulerState α × EulerState α :=
  let r := eulerMusclComponent L w density i
  let m := eulerMusclComponent L w momentum i
  let e := eulerMusclComponent L w energy i
  selectEulerPair valid u[i] (triple r.1 m.1 e.1) (triple r.2 m.2 e.2)

/-- Componentwise conservative MUSCL with owner-local paired fallback. -/
def eulerMusclCell (L : Limiter) (valid : EulerState α → Bool) (w : Array α)
    (u : Array (EulerState α)) (i : Fin u.size) : EulerState α × EulerState α :=
  eulerMusclFromColumns L valid w u (eulerColumn u 0) (eulerColumn u 1) (eulerColumn u 2) i

/-- Forward Euler with conservative MUSCL traces and physical Euler Rusanov fluxes. -/
def eulerMusclStep [OfNat α 1] (L : Limiter) (γ : α) (sqrt : α → α)
    (valid : EulerState α → Bool) (dt : α) (w : Array α) (u : Array (EulerState α)) :
    Array (EulerState α) :=
  let density := eulerColumn u 0
  let momentum := eulerColumn u 1
  let energy := eulerColumn u 2
  reconstructedStep (euler 1 two γ Scalar.abs sqrt Scalar.max) half dt w u
    (eulerMusclFromColumns L valid w u density momentum energy)

/-- The cell formula in terms of the public scalar differences and paired fallback. -/
theorem eulerMusclCell_eq (L : Limiter) (valid : EulerState α → Bool) (w : Array α)
    (u : Array (EulerState α)) (i : Fin u.size) :
    eulerMusclCell L valid w u i =
      let pair (k : Fin 3) : α × α :=
        let v := u.map (fun q => q k)
        let j : Fin v.size := Fin.cast Array.size_map.symm i
        let halfSlope := limiterSlope L (nuBackDiff w v j) (nuFwdDiff w v j) / two
        (v[j] - halfSlope, v[j] + halfSlope)
      selectEulerPair valid u[i] (triple (pair 0).1 (pair 1).1 (pair 2).1)
        (triple (pair 0).2 (pair 1).2 (pair 2).2) := rfl

/-- The prepared columns implement the same cell callback used by the public step formula. -/
theorem eulerMusclStep_eq_reconstructedStep [OfNat α 1] (L : Limiter) (γ : α) (sqrt : α → α)
    (valid : EulerState α → Bool) (dt : α) (w : Array α) (u : Array (EulerState α)) :
    eulerMusclStep L γ sqrt valid dt w u =
      reconstructedStep (euler 1 two γ Scalar.abs sqrt Scalar.max) half dt w u
        (eulerMusclCell L valid w u) := rfl

/-- U-L3. Aligned width lookups give the accepted minmod pair for every arithmetic and unused ε. -/
theorem eulerMusclCell_minmod [∀ n, OfNat α n] (ε : α) (valid : EulerState α → Bool)
    (w : Array α) (u : Array (EulerState α)) (hw : w.size = u.size) (i : Fin u.size) :
    eulerMusclCell .minmod valid w u i = eulerCell .minmod ε valid w u i := by
  let pair (k : Fin 3) : α × α :=
    let v := u.map (fun q => q k)
    let j : Fin v.size := Fin.cast Array.size_map.symm i
    let s := limiterSlope .minmod (nuBackDiff w v j) (nuFwdDiff w v j) / two
    (v[j] - s, v[j] + s)
  have component (k : Fin 3) : pair k = eulerComponent .minmod ε w u i k := by
    simp [pair, eulerComponent, limiterSlope, nuBackDiff, nuFwdDiff, prevIdx, nextIdx,
      widthAt, Array.getD, hw, pred_mod_lt i, succ_mod_lt i, Fin.getElem_fin]
    exact ⟨rfl, rfl⟩
  rw [eulerMusclCell_eq]
  change selectEulerPair valid u[i] (triple (pair 0).1 (pair 1).1 (pair 2).1)
      (triple (pair 0).2 (pair 1).2 (pair 2).2) = _
  rw [component 0, component 1, component 2]
  rfl

/-- U-L3. With one width per state, the complete Euler MUSCL minmod array equals the accepted step. -/
theorem eulerMusclStep_minmod [∀ n, OfNat α n] (γ ε : α) (sqrt : α → α)
    (valid : EulerState α → Bool) (dt : α) (w : Array α) (u : Array (EulerState α))
    (hw : w.size = u.size) :
    eulerMusclStep .minmod γ sqrt valid dt w u =
      reconstructedStep (euler 1 two γ Scalar.abs sqrt Scalar.max) half dt w u
        (eulerCell .minmod ε valid w u) := by
  rw [eulerMusclStep_eq_reconstructedStep, funext (eulerMusclCell_minmod ε valid w u hw)]
  unfold reconstructedStep FV.Periodic1D.advanceReconstructedArray FV.Periodic1D.advanceArray
  apply congrArg (Array.ofFn (n := u.size))
  funext i
  have hi : i.val < w.size := hw.symm ▸ i.isLt
  simp [widthAt, Array.getD, hi]


end FV1D
end CFDLean.Exec
