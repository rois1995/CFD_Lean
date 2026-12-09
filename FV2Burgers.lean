import CaseFile.Planar
import CFDLean.Exec.FV.Periodic2DCompatibility
import FV1DUnifiedDriver

namespace FV2Driver
open CFDLean.Exec CFDLean.Exec.FV CFDLean.Exec.Mesh2D

/-- Both periodic routes use the same field conversion, FE step and blend. -/
def periodicPhysics {n : Nat} (model : FV.Model Float (Area Float) Float)
    (profile : FV.Internal.ArithmeticProfile)
    (transfer : FV.Internal.ArithmeticProfile → NumericalTransfer (Area Float) Float)
    (mode : PeriodicMUSCL.Mode) (r : CaseFile.Planar.Resolved n) (shear : Float)
    (readout : Indexed2D.Topology Float (n * n) (2 * (n * n)) 0 →
      Values Float (n * n) → FV1DDriver.Radius) : FV1DDriver.Physics Float :=
  let mesh := r.grid.mesh
  let topology := Periodic2D.generatedTopology n Nat.toFloat shear
  let reconstruction := Reconstruction2D.reconstruct mesh topology r.seam mode 1
  let field (u : Array Float) : Values Float (n * n) := Vector.ofFn fun i => u[i.val]!
  ⟨Float.isFinite, "non-finite periodic state", fun u => readout topology (field u),
    fun dt u => (Periodic2D.step mesh topology r.seam model reconstruction (transfer profile) 1 dt (field u)).toArray,
    fun a u b v => Array.zipWith (fun x y => model.add (model.scale a x) (model.scale b y)) u v⟩

def burgersPhysics {n : Nat} (mode : PeriodicMUSCL.Mode) (r : CaseFile.Planar.Resolved n)
    (shear q : Float) : FV1DDriver.Physics Float :=
  periodicPhysics Periodic2D.burgersModel .periodicBurgers2D
    (fun profile => FV.Internal.rusanovScalar2DProfile profile Periodic2D.burgersModel Scalar.burgersFlux
      (fun area value => (area.1 + area.2) * value))
    mode r shear fun topology u => Periodic2D.burgersRadius r.grid.mesh topology r.seam Float.isFinite mode 1 q u

end FV2Driver
