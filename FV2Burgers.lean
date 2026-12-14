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
    fun a u b v => Array.zipWith (fun x y => model.add (model.scale a x) (model.scale b y)) u v,
    "invalid Rusanov face speed", none⟩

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

open Instances.BurgersHLL in
def selectedBurgersTransfer (flux : CaseFile.BurgersFlux) : NumericalTransfer (Area Float) Float :=
  match flux with
  | .hll => transfer diagonal
  | .rusanov => Instances.burgersDiagonalTransfer

def selectedBurgersStep {n ni nb : Nat} (records : CFDLean.Exec.Mesh2D.Mesh Float n ni nb)
    (topology : Indexed2D.Topology Float n ni nb) (flux : CaseFile.BurgersFlux)
    (exterior : Values Float nb) (dt : Float) (u : Array Float) :
    Values Float n × Values Float ni × Values Float nb :=
  Fixed2D.firstOrderStep records topology Instances.burgersDiagonal
    (scalarComponents Float) (selectedBurgersTransfer flux) 1 dt
    (Vector.ofFn fun i => u[i.val]!) exterior

open Instances.BurgersHLL in
def indexedBurgersPhysics {n ni nb : Nat} (records : CFDLean.Exec.Mesh2D.Mesh Float n ni nb)
    (topology : Indexed2D.Topology Float n ni nb) (flux : CaseFile.BurgersFlux)
    (exterior : Values Float nb) : FV1DDriver.Physics Float :=
  let mesh := Indexed2D.mesh records topology
  let indices := Indexed2D.cellIndex records topology
  let model := Instances.burgersDiagonal (α := Float)
  let components := scalarComponents Float
  let rate := match flux with
    | .hll => FV1DDriver.checkedHLLRate diagonal
    | .rusanov => diagonalFaceRate (m := mesh) model Float.isFinite
  let readout (u : Array Float) : FV1DDriver.Radius :=
    let traces := liftCells (m := mesh) model components firstOrder (fun i => #[i]) (fun i => u[i.val]!)
    let pairs := facePair (m := mesh) (fun (_ : Unit) _ tag _ => exterior[tag]) ()
      (traces.get indices (Indexed2D.incidenceIndex records topology))
    cellRateMaximum (m := mesh) indices 1 Float.isFinite rate pairs
  { valid := Float.isFinite
    invalid := "non-finite Burgers state"
    radius := readout
    fe := fun dt u => (selectedBurgersStep records topology flux exterior dt u).1.toArray
    blend := fun a u b v => Array.zipWith (fun x y => model.add (model.scale a x) (model.scale b y)) u v
    invalidRate := match flux with
      | .hll => "invalid Burgers HLL face signal, transfer or cell rate"
      | .rusanov => "invalid Rusanov face or cell rate" }

def periodicHLLPhysics {n : Nat} (r : CaseFile.Planar.Resolved n) (shear : Float) :
    FV1DDriver.Physics Float :=
  indexedBurgersPhysics r.grid.mesh (Periodic2D.generatedTopology n Nat.toFloat shear) .hll
    (Vector.ofFn Fin.elim0)

end FV2Driver
