import CaseFile.Planar
import CFDLean.Exec.FV.Periodic2DCompatibility
import FV1DUnifiedDriver

namespace FV2Driver
open CFDLean.Exec CFDLean.Exec.FV CFDLean.Exec.Mesh2D

private def periodicScalarPhysics {n : Nat} (model : FV.Model Float (Area Float) Float)
    (transfer : NumericalTransfer (Area Float) Float)
    (r : CaseFile.Planar.Resolved n) (topology : Indexed2D.Topology Float (n * n) (2 * (n * n)) 0)
    (reconstruction : ScalarReconstruction (Indexed2D.mesh r.grid.mesh topology))
    (readout : Values Float (n * n) → FV1DDriver.Radius) : FV1DDriver.Physics Float :=
  let field (u : Array Float) : Values Float (n * n) := Vector.ofFn fun i => u[i.val]!
  ⟨Float.isFinite, "non-finite periodic state", fun u => readout (field u),
    fun dt u => (Periodic2D.step r.grid.mesh topology r.seam model reconstruction transfer 1 dt (field u)).toArray,
    fun a u b v => Array.zipWith (fun x y => model.add (model.scale a x) (model.scale b y)) u v⟩

/-- Preserve the previously qualified scalar route and its arithmetic order. -/
def periodicPhysics {n : Nat} (model : FV.Model Float (Area Float) Float)
    (transfer : NumericalTransfer (Area Float) Float)
    (mode : PeriodicMUSCL.Mode) (r : CaseFile.Planar.Resolved n) (shear : Float)
    (readout : Indexed2D.Topology Float (n * n) (2 * (n * n)) 0 →
      Values Float (n * n) → FV1DDriver.Radius) : FV1DDriver.Physics Float :=
  let topology := Periodic2D.generatedTopology n Nat.toFloat shear
  let reconstruction := Reconstruction2D.reconstruct r.grid.mesh topology r.seam mode 1
  periodicScalarPhysics model transfer r topology reconstruction (readout topology)

def burgersPhysics {n : Nat} (mode : PeriodicMUSCL.Mode) (r : CaseFile.Planar.Resolved n)
    (shear q : Float) : FV1DDriver.Physics Float :=
  periodicPhysics Periodic2D.burgersModel Periodic2D.burgersTransfer
    mode r shear fun topology u => Periodic2D.burgersRadius r.grid.mesh topology r.seam Float.isFinite mode 1 q u

def directionalBurgersPhysics {n : Nat} (limiter : Limiter) (r : CaseFile.Planar.Resolved n)
    (q : Float) : FV1DDriver.Physics Float :=
  let topology := Periodic2D.generatedTopology n Nat.toFloat 0
  let traces := Reconstruction2D.directional r.grid.mesh topology limiter
  periodicScalarPhysics Periodic2D.burgersModel Periodic2D.burgersTransfer r topology traces
    (Periodic2D.burgersRadiusWith r.grid.mesh topology r.seam Float.isFinite traces q)

end FV2Driver
