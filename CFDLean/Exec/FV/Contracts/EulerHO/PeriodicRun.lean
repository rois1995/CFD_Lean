import CFDLean.Exec.FV.Contracts.EulerHO.PhysicalRun
import CFDLean.Exec.FV.Contracts.EulerHO.PeriodicLift
import CaseFile.Planar

/-! Case adapters for the established periodic kernels and stage recorder. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Lean EulerBoundary
open Mesh2D (Values)
open CaseFile (D Obj)

private def refusal (reason : String) : PhysicalRunFailure :=
  ⟨0, ⟨{ reason }, 0, none, false⟩⟩

private def inputJson (root : Obj) (method : FV1D.TimeIntegrator) (schedule : Schedule)
    (geometricLine : Bool) : D Json := do
  let scheme ← root.req "scheme"
  let fields ← scheme.getObj?
  let methodName := match method with
    | .forwardEuler => "fe"
    | .ssprk2 => "ssprk2"
    | .ssprk3 => "ssprk3"
  let time ← match schedule with
    | .cfl _ => root.req "time"
    | .steps _ count cfl =>
      pure <| Json.mkObj [("policy", toJson "fixed"), ("integrator", toJson methodName),
        ("steps", toJson count), ("cfl", toJson cfl), ("cfl_max", toJson cfl)]
  let inputKeys := root.kvs.filter fun (key, _) => key != "evidence" && key != "scheme" && key != "time"
  -- The line sampler needs only geometry and data. Its legacy limiter guard does not describe the F9 operator.
  let sampledScheme := if geometricLine then
    Json.mkObj [("reconstruction", toJson "first-order")]
    else Json.obj ((((fields.erase "correction").erase "rusanov_speed").erase "invariant_domain").erase "flux")
  return Json.mkObj (inputKeys ++ [("scheme", sampledScheme), ("time", time)])

private def periodicConfig (dimension : Nat) (mesh : PhysicalMesh) (gamma : Float)
    (constants : Array CaseFile.Constant) : D PhysicalConfig := do
  let Decidable.isTrue zero := (inferInstance : Decidable (mesh.outside = 0))
    | throw "periodic-has-boundary"
  let g ← (exactWord gamma).mapError (·.reason)
  return ⟨dimension, mesh, #[], Vector.ofFn (fun f => Fin.elim0 (Fin.cast zero f)),
    constants.map (·.value), gamma, g⟩

private def periodicGeometric {n : Nat} (widths : Values Float n)
    (values : Fin n → Float) (cell : Fin n) (side : (Periodic1D.mesh widths.get (1 : Float)).Incidence) :
    Float :=
  let center := values cell
  let before := prevIdx cell
  let after := nextIdx cell
  let sample : BoundedReconstruction.GeometricLineSample Float :=
    ⟨values before, center, values after, widths[cell]/2, (widths[cell]+widths[after])/2⟩
  let (l, r) := sample.endpoints
  if side.2 then r else l

private def periodicLine (input : Json) (scheme : Scheme) (method : FV1D.TimeIntegrator)
    (schedule : Schedule) (profile : StageProfile) (expansion : Option Nat) (expandAll : Bool) (recordMeanRefusal : Bool) :
    Except PhysicalRunFailure StageRun := do
  let c ← (CaseFile.decode input.compress).mapError refusal
  let .euler gamma := c.model | throw (refusal "f9-euler-required")
  let Decidable.isTrue size := (inferInstance : Decidable (2 ≤ c.cells))
    | throw (refusal "insufficient-periodic-line-cells")
  let resolved ← (CaseFile.resolve c none (some 0)).mapError refusal
  let widths ← (Multidimensional.NativeReplay.fitSize c.cells resolved.mesh.widths).mapError refusal
  let centres ← (Multidimensional.NativeReplay.fitSize c.cells resolved.mesh.centers).mapError refusal
  let mesh ← (periodicLineGeometry size widths centres).mapError refusal
  let config ← (periodicConfig 1 mesh gamma c.constants).mapError refusal
  let embed : Array Float → Except String NativeState
    | #[density, momentum, energy] => .ok #v[density, momentum, 0, energy]
    | _ => .error "invalid-periodic-line-state"
  let reference (time : Float) : D (Option Json) := c.exact.mapM fun condition => do
    let values ← CaseFile.sample "$.exact_solution" c.model (c.constants.map (·.value))
      resolved.mesh condition time
    let rows ← values.mapM embed
    return Json.mkObj [("level", toJson "sampled-reference"), ("time_word", toJson (CaseFile.word time)),
      ("state_words", toJson (rows.map nativeWords))]
  let initial ← (resolved.initial.mapM embed).mapError refusal
  let initial ← (Multidimensional.NativeReplay.fitSize config.mesh.cells initial).mapError refusal
  let sites ← (periodicLineSites config.mesh).mapError refusal
  let requested : PhysicalOptions := ⟨config, initial, scheme, method, schedule, profile, none, expansion, expandAll⟩
  match scheme.reconstruction with
  | .firstOrder =>
    runScheduled requested sites (pure ∘ liftFirstSamples 1) integratePoint false reference
      (recordMeanRefusal := recordMeanRefusal)
  | .muscl name =>
    let reconstruction : ScalarReconstruction (Periodic1D.mesh widths.get (1 : Float)) ←
      if name == "barth-jespersen" then pure (periodicGeometric widths) else do
        let some limit := limiterOfName? name | throw (refusal "invalid-f9-limiter")
        pure (Periodic1D.muscl (limiterSlope limit))
    let lift (u : Cells Float config.mesh.cells) := do
      let states ← Multidimensional.NativeReplay.fitSize c.cells u.toArray
      return periodicLineSamples widths reconstruction false states
    runScheduled requested sites lift integratePoint false reference
      (some (periodicLineRange config.gammaExact config.mesh.exact.volume false))
      (recordMeanRefusal := recordMeanRefusal)
  | .weno epsilon =>
    unless 5 ≤ c.cells do throw (refusal "insufficient-periodic-weno-cells")
    let lift (u : Cells Float config.mesh.cells) := do
      let states ← Multidimensional.NativeReplay.fitSize c.cells u.toArray
      return periodicLineSamples widths (Periodic1D.wenoJS5 epsilon) true states
    runScheduled requested sites lift integratePoint true reference
      (some (periodicLineRange config.gammaExact config.mesh.exact.volume true))
      (recordMeanRefusal := recordMeanRefusal)

private def periodicPlane (read : Obj → D CaseFile.Planar.Case) (input : Json) (scheme : Scheme)
    (method : FV1D.TimeIntegrator) (schedule : Schedule) (integrateGauss : FaceIntegration 3)
    (profile : StageProfile) (expansion : Option Nat) (expandAll : Bool)
    (recordMeanRefusal : Bool) : Except PhysicalRunFailure StageRun := do
  let (root, version) ← (CaseFile.Planar.caseHeader input.compress).mapError refusal
  unless version == 2 do throw (refusal "f9-planar-schema")
  let c ← (read root).mapError refusal
  let .euler gamma := c.model | throw (refusal "f9-euler-required")
  let Decidable.isTrue support := (inferInstance : Decidable (2 ≤ c.cells))
    | throw (refusal "insufficient-periodic-planar-cells")
  let native ← (CaseFile.Planar.resolve c support).mapError refusal
  let mesh ← (periodicTensorGeometry support c.shear native.grid).mapError refusal
  let config ← (periodicConfig 2 mesh gamma c.constants).mapError refusal
  let some values := native.initial.euler? | throw (refusal "f9-euler-required")
  let initial ← (Multidimensional.NativeReplay.fitSize config.mesh.cells values).mapError refusal
  let requested : PhysicalOptions := ⟨config, initial, scheme, method, schedule, profile, none, expansion, expandAll⟩
  let reference (time : Float) : D (Option Json) := do
    let samples ← CaseFile.Planar.reference c native (some time)
    samples.mapM fun samples => do
      let some rows := samples.euler? | throw "f9-euler-reference-required"
      return Json.mkObj [("level", toJson "sampled-reference"), ("time_word", toJson (CaseFile.word time)),
        ("state_words", toJson (rows.map nativeWords))]
  let Decidable.isTrue cellCount := (inferInstance : Decidable (config.mesh.cells = c.cells*c.cells))
    | throw (refusal "wrong-periodic-cell-count")
  let range (wide : Bool) : EpoRange config.mesh.cells := fun values cell =>
    periodicTensorRange config.gammaExact c.cells wide (values.cast cellCount) (Fin.cast cellCount cell)
  let topology := Periodic2D.generatedTopology c.cells Nat.toFloat c.shear
  match scheme.reconstruction with
  | .firstOrder =>
    let sites ← (periodicTensorSites config.mesh native.grid midpointRule).mapError refusal
    runScheduled requested sites (pure ∘ liftFirstSamples 2) integratePoint false reference
      (recordMeanRefusal := recordMeanRefusal)
  | .muscl name =>
    let lift : ScalarReconstruction (Indexed2D.mesh native.grid.mesh topology) ←
      if name == "barth-jespersen" then
        pure (Reconstruction2D.reconstruct native.grid.mesh topology native.seam .musclBJ 1)
      else if name == "none" then
        pure (Reconstruction2D.reconstruct native.grid.mesh topology native.seam .musclNone 1)
      else do
        let some limiter := limiterOfName? name | throw (refusal "invalid-f9-limiter")
        pure (Reconstruction2D.directional native.grid.mesh topology limiter)
    let sites ← (periodicTensorSites config.mesh native.grid midpointRule).mapError refusal
    let reconstruct (u : Cells Float config.mesh.cells) := do
      let states ← Multidimensional.NativeReplay.fitSize (c.cells*c.cells) u.toArray
      return periodicTensorMusclSamples native.grid topology lift states
    runScheduled requested sites reconstruct integratePoint false reference (some (range false))
      (recordMeanRefusal := recordMeanRefusal)
  | .weno epsilon =>
    unless 5 ≤ c.cells do throw (refusal "insufficient-periodic-weno-cells")
    let sites ← (periodicTensorSites config.mesh native.grid gaussRule).mapError refusal
    let lift (u : Cells Float config.mesh.cells) := do
      let states ← Multidimensional.NativeReplay.fitSize (c.cells*c.cells) u.toArray
      return periodicTensorWenoSamples native.grid epsilon states
    runScheduled requested sites lift integrateGauss true reference (some (range true))
      (recordMeanRefusal := recordMeanRefusal)

def runPeriodic (readPlanar : Obj → D CaseFile.Planar.Case) (dimension : Nat) (json : Json)
    (integrateGauss : FaceIntegration 3) (profile : StageProfile) (expansion : Option Nat) (expandAll : Bool) (recordMeanRefusal : Bool := false) :
    Except PhysicalRunFailure StageRun := do
  let root ← (CaseFile.obj "$" json ["schema_version", "description", "constants", "model", "mesh",
    "initial_condition", "exact_solution", "scheme", "time", "evidence"]).mapError refusal
  if let some raw := root.get? "evidence" then
    let evidence ← (CaseFile.obj (root.at "evidence") raw ["kind"]).mapError refusal
    let kind ← (evidence.req "kind").mapError refusal
    let _ ← (CaseFile.choice (evidence.at "kind") [profile.evidence] kind).mapError refusal
  let scheme ← ((root.req "scheme").bind decodeSchemeOptions).mapError refusal
  let (method, schedule) ← ((root.req "time").bind decodeSchedule).mapError refusal
  let geometricLine := dimension == 1 && (match scheme.reconstruction with
    | .muscl "barth-jespersen" => true
    | _ => false)
  let input ← (inputJson root method schedule geometricLine).mapError refusal
  let result ← if dimension == 1 then periodicLine input scheme method schedule profile expansion expandAll recordMeanRefusal
    else periodicPlane readPlanar input scheme method schedule integrateGauss profile expansion expandAll recordMeanRefusal
  return { result with body := result.body.setObjVal! "boundary_mode" (toJson "periodic") }

end CFDLean.Exec.FV.Contracts.EulerHO
