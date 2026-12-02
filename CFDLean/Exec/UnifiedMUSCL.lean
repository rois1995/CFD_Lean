import CFDLean.Exec.EulerReconstruction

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

end FV1D
end CFDLean.Exec
