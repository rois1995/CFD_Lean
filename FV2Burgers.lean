import CaseFile.Planar
import CFDLean.Exec.PeriodicBurgers
import FV1DUnifiedDriver

namespace FV2Driver
open CFDLean.Exec CFDLean.Exec.Mesh2D

def burgersPhysics {n : Nat} (mode : PeriodicMUSCL.Mode) (r : CaseFile.Planar.Resolved n)
    (q : Float) (integrator : FV1D.TimeIntegrator) : FV1DDriver.Physics Float :=
  let mesh := r.grid.mesh
  let field (u : Array Float) : Values Float (n * n) := Vector.ofFn fun i => u[i.val]!
  let radius (u : Array Float) : FV1DDriver.Radius := do
    let traces := PeriodicBurgers.stageDissipations mode 1 mesh r.seam (field u)
    if let some bad := traces.toArray.findIdx? (fun (l, r, a) => !(l.isFinite && r.isFinite && a.isFinite)) then
      return ← .error (((mesh.interior.toArray[bad]?).map (·.owner.val)).getD 0)
    let rates := PeriodicBurgers.localRates mesh (Vector.ofFn fun j => traces[j].2.2)
    if let some cell := rates.toArray.findIdx? (fun rate => !rate.isFinite) then return ← .error cell
    let result := PeriodicBurgers.speed q rates
    if !result.1.isFinite then return ← .error result.2
    return result
  let fe := PeriodicBurgers.forwardEuler mode 1 mesh r.seam
  let advance := match integrator with
    | .forwardEuler => fe
    | .ssprk2 => PeriodicBurgers.ssprk2 mode 1 mesh r.seam
    | .ssprk3 => PeriodicBurgers.ssprk3 mode 1 mesh r.seam
  ⟨Float.isFinite, "non-finite periodic state", radius,
    fun dt u => (fe dt (field u)).toArray,
    fun a u b v => Array.zipWith (fun x y => a * x + b * y) u v,
    fun dt u => (advance dt (field u)).toArray⟩

end FV2Driver
