import CFDLean.Exec.FV.Contracts.EulerHO.PhysicalLift

/-! Quadrature node evaluations feed the native physical stage and its ledger. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Mesh2D (Area Values)
open EulerBoundary

abbrev NativeState := CartesianEuler.State Float
abbrev FaceModel := Model Float (Area Float) NativeState
abbrev FaceSelector (E : Type) :=
  Area Float → NativeState → NativeState → Except FaceFailure (Float × E)

structure InteriorNode (E : Type) where
  left : NativeState
  right : NativeState
  realized : NativeInterior
  selection : E

structure BoundaryNode (E : Type) where
  owner : NativeState
  realized : NativeBoundary
  selection : Option E

/-- The node records are those consumed to compute the transfer and rate below. -/
structure IntegratedFace (n q : Nat) (Node : Type) where
  geometry : FaceNodes n q
  nodes : Values Node q
  rate : Float
  transfer : NativeState

def IntegratedFace.access {n q : Nat} {Node : Type} : NativeFaceAccess (IntegratedFace n q Node) :=
  ⟨IntegratedFace.rate, IntegratedFace.transfer⟩

abbrev FaceIntegration (q : Nat) :=
  FaceModel → Values Float q → Values NativeState q → NativeState

/-- The one-point rule uses the prepared integrated transfer directly. -/
def integratePoint : FaceIntegration 1 :=
  fun _ _ transfers => transfers[0]

def assembleFace {n q : Nat} {Node : Type}
    (model : FaceModel) (integrate : FaceIntegration q) (geometry : FaceNodes n q)
    (access : NativeFaceAccess Node) (evaluate : Fin q → Except FaceFailure Node) :
    Except FaceFailure (IntegratedFace n q Node) := do
  let nodes ← Vector.ofFnM evaluate
  let transfer := integrate model geometry.weights (nodes.map access.transfer)
  let rate := Fin.foldl q (fun best j => max best (access.rate nodes[j])) 0
  unless transfer.toArray.all Float.isFinite do throw { reason := "nonfinite-integrated-transfer" }
  return ⟨geometry, nodes, rate, transfer⟩

/-- The aggregate rate and transfer are projections of the same actually evaluated nodes. -/
theorem applied_transfer_refines {n q : Nat} {Node : Type}
    (model : FaceModel) (integrate : FaceIntegration q) (geometry : FaceNodes n q)
    (access : NativeFaceAccess Node) (evaluate : Fin q → Except FaceFailure Node)
    (face : IntegratedFace n q Node) (checked : assembleFace model integrate geometry access evaluate = .ok face) :
    face.geometry = geometry ∧
      face.transfer = integrate model geometry.weights (face.nodes.map access.transfer) ∧
      face.rate = Fin.foldl q (fun best j => max best (access.rate face.nodes[j])) 0 := by
  unfold assembleFace at checked
  obtain ⟨nodes, _, accepted⟩ := EulerFace.faceBind_ok checked
  dsimp only at accepted
  split at accepted
  · cases accepted
    exact ⟨rfl, rfl, rfl⟩
  · cases accepted

/-- Read the final owner and neighbor traces once per face. The boundary law
is evaluated on each actual owner trace, at that node and the stage visit time. -/
def preparePhysicalFaces {e : Type} {q : Nat} (c : PhysicalConfig) (sites : PhysicalSites c.mesh q)
    (lift : Cells Float c.mesh.cells → Except String (PhysicalSamples NativeState q))
    (select : FaceModel → FaceSelector e) (integrate : FaceIntegration q) :
    NativeFacePreparation c (IntegratedFace c.mesh.cells q (InteriorNode e))
      (IntegratedFace c.mesh.cells q (BoundaryNode e)) (PhysicalSamples NativeState q) :=
  fun model label time u => do
    let traces ← (lift u).mapError fun reason => ⟨{ reason }, label, none, false⟩
    let valid u := model.testAdmissible u && (exactState u).toOption.any (admissibleQ c.gammaExact)
    (traces.check c.dimension c.mesh.cells valid).mapError fun reason => ⟨{ reason }, label, none, false⟩
    let select := select model
    let inside ← Vector.ofFnM fun f : Fin c.mesh.inside => do
      let (geometry, other) := sites.interior[f]
      let fail reason : StageFailure := ⟨{ reason }, label, some f.val, false⟩
      let left ← (traces.trace geometry.owner).mapError fail
      let right ← (traces.trace other).mapError fail
      let access : NativeFaceAccess (InteriorNode e) :=
        ⟨fun node => node.realized.rate, fun node => node.realized.transfer⟩
      (assembleFace model integrate geometry access (fun q => do
        let l := left[q]
        let r := right[q]
        let (realized, selection) ← nativeInteriorWith model select geometry.area l r
        return ⟨l, r, realized, selection⟩)).mapError fun problem => ⟨problem, label, some f.val, false⟩
    let outside ← Vector.ofFnM fun f : Fin c.mesh.outside => do
      let geometry := sites.boundary[f]
      let owner ← (traces.trace geometry.owner).mapError fun reason => ⟨{ reason }, label, some f.val, true⟩
      let access : NativeFaceAccess (BoundaryNode e) :=
        ⟨fun node => node.realized.coefficient, fun node => node.realized.transfer⟩
      (assembleFace model integrate geometry access (fun q => do
        let u := owner[q]
        let (realized, selection) ← prepareNativeBoundaryWith model select c.gamma geometry.area u
          (c.patch f).policy (c.sampleAt f geometry.locations[q] time)
        return ⟨u, realized, selection⟩)).mapError fun problem => ⟨problem, label, some f.val, true⟩
    return (inside, outside, traces)

end CFDLean.Exec.FV.Contracts.EulerHO
