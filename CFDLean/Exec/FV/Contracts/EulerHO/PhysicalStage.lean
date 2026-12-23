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

def preparePhysicalSamples {q : Nat} (c : PhysicalConfig)
    (lift : Cells Float c.mesh.cells → Except String (PhysicalSamples NativeState q))
    (model : FaceModel) (label : Nat) (u : Cells Float c.mesh.cells) :
    Except StageFailure (PhysicalSamples NativeState q) := do
  let traces ← (lift u).mapError fun reason => ⟨{ reason }, label, none, false⟩
  let valid u := model.testAdmissible u && (exactState u).toOption.any (admissibleQ c.gammaExact)
  (traces.check c.dimension c.mesh.cells valid).mapError fun reason => ⟨{ reason }, label, none, false⟩
  return traces

private def interiorAccess {e : Type} : NativeFaceAccess (InteriorNode e) :=
  ⟨fun node => node.realized.rate, fun node => node.realized.transfer⟩

private def boundaryAccess {e : Type} : NativeFaceAccess (BoundaryNode e) :=
  ⟨fun node => node.realized.coefficient, fun node => node.realized.transfer⟩

private def interiorEvaluator {n q : Nat} {e : Type} (model : FaceModel) (select : FaceSelector e)
    (geometry : FaceNodes n q) (face : Nat) (left right : Values NativeState q)
    (j : Fin q) : Except FaceFailure (InteriorNode e) := do
  let l := left[j]
  let r := right[j]
  let (realized, selection) ← (nativeInteriorWith model select geometry.area l r).mapError
    fun problem => problem.atSite (.interior face j.val)
  return ⟨l, r, realized, selection⟩

private def boundaryEvaluator {q : Nat} {e : Type} (c : PhysicalConfig)
    (model : FaceModel) (select : FaceSelector e) (geometry : FaceNodes c.mesh.cells q)
    (face : Fin c.mesh.outside) (time : Float) (owner : Values NativeState q)
    (j : Fin q) : Except FaceFailure (BoundaryNode e) := do
  let u := owner[j]
  let (realized, selection) ← (prepareNativeBoundaryWith model select c.gamma geometry.area u
    (c.patch face).policy (c.sampleAt face geometry.locations[j] time)).mapError
      fun problem => problem.atSite (.boundary face.val j.val)
  return ⟨u, realized, selection⟩

/-- Read the final owner and neighbor traces once per face. The boundary law
is evaluated on each actual owner trace, at that node and the stage visit time. -/
def preparePhysicalFaces {e : Type} {q : Nat} (c : PhysicalConfig) (sites : PhysicalSites c.mesh q)
    (lift : Cells Float c.mesh.cells → Except String (PhysicalSamples NativeState q))
    (select : FaceModel → FaceSelector e) (integrate : FaceIntegration q) :
    NativeFacePreparation c (IntegratedFace c.mesh.cells q (InteriorNode e))
      (IntegratedFace c.mesh.cells q (BoundaryNode e)) (PhysicalSamples NativeState q) :=
  fun model label time u => do
    let traces ← preparePhysicalSamples c lift model label u
    let select := select model
    let inside ← Vector.ofFnM fun f : Fin c.mesh.inside => do
      let (geometry, other) := sites.interior[f]
      let fail reason : StageFailure := ⟨{ reason }, label, some f.val, false⟩
      let left ← (traces.trace geometry.owner).mapError fail
      let right ← (traces.trace other).mapError fail
      (assembleFace model integrate geometry interiorAccess
        (interiorEvaluator model select geometry f.val left right)).mapError
          fun problem => ⟨problem, label, some f.val, false⟩
    let outside ← Vector.ofFnM fun f : Fin c.mesh.outside => do
      let geometry := sites.boundary[f]
      let owner ← (traces.trace geometry.owner).mapError fun reason => ⟨{ reason }, label, some f.val, true⟩
      (assembleFace model integrate geometry boundaryAccess
        (boundaryEvaluator c model select geometry f time owner)).mapError
          fun problem => ⟨problem, label, some f.val, true⟩
    return (inside, outside, traces)

structure LocatedStageFailure where
  stage : StageFailure
  node : Option Nat := none

private abbrev FaceScan := StateT (Option LocatedStageFailure) (Except LocatedStageFailure)

/-- Inspect every independently resolvable site before accepting a
recoverable high-endpoint refusal. A fatal failure stops at its own site. -/
private def scanFace {n q : Nat} {Node : Type}
    (model : FaceModel) (integrate : FaceIntegration q) (geometry : FaceNodes n q)
    (access : NativeFaceAccess Node) (evaluate : Fin q → Except FaceFailure Node)
    (locate : FaceFailure → Option Nat → LocatedStageFailure)
    (recoverable : FaceFailure → Bool) : FaceScan (Option (IntegratedFace n q Node)) := do
  let nodes ← Vector.ofFnM fun j : Fin q => do
    match evaluate j with
    | .ok node => return some node
    | .error problem =>
      let failure := locate problem (some j.val)
      if recoverable problem then
        modify fun previous => previous.or (some failure)
        return none
      else throw failure
  let some all := nodes.mapM id | return none
  let face ← (assembleFace model integrate geometry access (fun j => pure all[j])).mapError
    fun problem => locate problem none
  return some face

def inspectPhysicalFaces {e : Type} {q : Nat} (c : PhysicalConfig) (sites : PhysicalSites c.mesh q)
    (traces : PhysicalSamples NativeState q) (select : FaceModel → FaceSelector e)
    (integrate : FaceIntegration q) (recoverable : FaceFailure → Bool) (model : FaceModel)
    (label : Nat) (time : Float) :
    Except LocatedStageFailure
      (Except LocatedStageFailure
        (Values (IntegratedFace c.mesh.cells q (InteriorNode e)) c.mesh.inside ×
         Values (IntegratedFace c.mesh.cells q (BoundaryNode e)) c.mesh.outside)) := do
  let scan : FaceScan _ := do
    let select := select model
    let inside ← Vector.ofFnM fun f : Fin c.mesh.inside => do
      let (geometry, other) := sites.interior[f]
      let locate problem node : LocatedStageFailure := ⟨⟨problem, label, some f.val, false⟩, node⟩
      let left ← (traces.trace geometry.owner).mapError fun reason => locate { reason } none
      let right ← (traces.trace other).mapError fun reason => locate { reason } none
      scanFace model integrate geometry interiorAccess
        (interiorEvaluator model select geometry f.val left right) locate recoverable
    let outside ← Vector.ofFnM fun f : Fin c.mesh.outside => do
      let geometry := sites.boundary[f]
      let locate problem node : LocatedStageFailure := ⟨⟨problem, label, some f.val, true⟩, node⟩
      let owner ← (traces.trace geometry.owner).mapError fun reason => locate { reason } none
      scanFace model integrate geometry boundaryAccess
        (boundaryEvaluator c model select geometry f time owner) locate recoverable
    return (inside.mapM id, outside.mapM id)
  let ((inside, outside), refusal) ← scan.run none
  if let some failure := refusal then return .error failure
  let some allInside := inside | throw { stage := { problem := { reason := "missing-high-interior" }, label } }
  let some allOutside := outside | throw { stage := { problem := { reason := "missing-high-boundary" }, label } }
  return .ok (allInside, allOutside)

end CFDLean.Exec.FV.Contracts.EulerHO
