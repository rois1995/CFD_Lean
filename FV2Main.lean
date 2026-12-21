import CFDLean.Exec.FV.Contracts.EulerFace.Driver
import CFDLean.Exec.FV.Contracts.EulerBoundary.Driver
import CFDLean.Exec.FV.Contracts.EulerHO.Driver
import CFDLean.Exec.FV.Contracts.Multidimensional.DirectionalNeighbors
import FV2Burgers
import RunOutput
import CFDLean.Exec.PeriodicMUSCL
import CaseFile.Indexed
import FV1DUnifiedDriver
import CFDLean.Exec.FV.CartesianBurgers
import CFDLean.Exec.FV.CartesianEuler
import CFDLean.Exec.FV.Contracts.Multidimensional.NativeCapture
import CFDLean.Exec.FV.Contracts.LongHorizon.NativeRun
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerCartesianBranches

open CFDLean.Exec.Mesh2D Lean

open CFDLean.Exec.FV
open CFDLean.Exec.FV.Contracts.Multidimensional

private def indexedTopology (r : CaseFile.Indexed.Records) :
    Indexed2D.Topology Float r.cells.size r.faces.size r.boundaries.size where
  Node := Fin r.cells.size × Nat
  Edge := Indexed2D.Face r.faces.size r.boundaries.size
  nodePosition := fun (cell, vertex) => r.cells[cell].vertices[vertex]!
  cellNodes := fun cell => Array.ofFn fun vertex : Fin r.cells[cell].vertices.size => (cell, vertex.val)
  faceEdges := fun face => #[face]

private def line (label : String) (xs : List Float) : IO Unit :=
  IO.println (String.intercalate " " (label :: xs.map toString))

private def report2d (c : CaseFile.Indexed.Case) (dt : Float) (steps : Nat) {S : Type}
    (operations : Model Float (Area Float) S)
    (step : Indexed2D.Topology Float c.records.cells.size c.records.faces.size c.records.boundaries.size →
      Values S c.records.cells.size → Values S c.records.boundaries.size →
      Values S c.records.cells.size × Values S c.records.faces.size × Values S c.records.boundaries.size)
    (coords : S → List Float)
    (u : Values S c.records.cells.size)
    (exterior : Values S c.records.cells.size → Values S c.records.boundaries.size)
    (valid : S → Bool) (dump : Bool) (output : Option RunOutput.Options) (model : String) (args : List String)
    (parameters : List (String × Json)) (components : List String) : IO Unit := do
  let m := c.mesh
  let topology := indexedTopology c.records
  let amount := fun (state : Values S c.records.cells.size) =>
    Fin.foldl c.records.cells.size (fun acc i => operations.add acc (operations.scale m.volume[i] state[i])) operations.zero
  let writer ← output.mapM fun options => do
    let cells := c.records.cells.map fun cell =>
      { x := cell.center.1, y := cell.center.2, measure := cell.volume, vertices := cell.vertices.toList }
    let writer ← RunOutput.start options cells components (u.toArray.map coords) [
      ("executable", toJson "fv2d"), ("model", toJson model), ("arguments", toJson args),
      ("flux", toJson (if model == "euler" then "rusanov" else "upwind")),
      ("reconstruction", toJson "first-order"), ("limiter", .null),
      ("time_integrator", toJson "forward-euler"), ("cfl_limit", .null),
      ("timestep_policy", toJson "fixed-benchmark-step"), ("parameters", Json.mkObj parameters),
      ("mesh", Json.mkObj [("dimension", toJson (2 : Nat)), ("cells", toJson c.records.cells.size),
        ("kind", toJson c.name), ("boundary", toJson (if model == "euler" then "copy-owner" else "prescribed"))])]
    writer.sample 0 0 0 (u.toArray.map coords) none none
    return writer
  let mut state := u
  let mut faces := #[]
  let mut boundary := operations.zero
  for i in [:steps] do
    let (next, fs, bs) := step topology state (exterior state)
    for (value, j) in next.toArray.zipIdx do
      unless valid value do
        throw (IO.userError s!"run stopped at step {i + 1}: invalid updated state in cell {j}")
    state := next
    faces := fs.toArray
    boundary := bs.toArray.foldl operations.add operations.zero
    if let some w := writer then
      w.sample (i + 1) ((i + 1).toFloat * dt) dt (state.toArray.map coords) none none
        (i + 1 == steps) (coords boundary)
  if let some w := writer then
    w.finish steps (steps.toFloat * dt)
  line "before" (coords (amount u))
  line "boundary" (coords boundary)
  line "after" (coords (amount state))
  if dump then
    for q in faces do line "face" (coords q)
    for q in state.toArray do line "cell" (coords q)

open CaseFile.Planar (EulerCell eulerCell) in
private def eulerCellModel (gamma : Float) : Model Float (Area Float) EulerCell :=
  CartesianEuler.model gamma Float.abs Float.sqrt max (CaseFile.Planar.eulerAdmissible gamma)

open CaseFile.Planar (EulerCell eulerCell) in
theorem FV2Driver.eulerCellModel_eq_nativeComponents (gamma : Float) :
    let valid := CaseFile.Planar.eulerAdmissible gamma
    let base := Fixed2D.eulerModel gamma Float.abs Float.sqrt max (fun u => valid (eulerCell u) = true)
      (fun u => valid (eulerCell u))
    eulerCellModel gamma = ({
      zero := eulerCell base.zero
      add := fun l r => eulerCell (base.add l.get r.get)
      sub := fun l r => eulerCell (base.sub l.get r.get)
      scale := fun a u => eulerCell (base.scale a u.get)
      flux := fun area u => eulerCell (base.flux area u.get)
      speed := fun area l r => base.speed area l.get r.get
      admissible := fun u => valid u = true
      testAdmissible := valid } : Model Float (Area Float) EulerCell) := rfl

open CaseFile.Planar (EulerCell) in
private def eulerPhysics {n ni nb : Nat} (records : CFDLean.Exec.Mesh2D.Mesh Float n ni nb)
    (topology : Indexed2D.Topology Float n ni nb) (gamma : Float)
    (exterior : Values EulerCell n → Values EulerCell nb)
    (reconstruction : Option (ScalarReconstruction (Indexed2D.mesh records topology)) := none)
    (stencil : Fin n → Array (Fin n) := fun i => #[i]) : FV1DDriver.Physics EulerCell :=
  let mesh := Indexed2D.mesh records topology
  let valid := CaseFile.Planar.eulerAdmissible gamma
  let model := eulerCellModel gamma
  let flux := rusanov model (1 / 2)
  let field (state : Array EulerCell) : Values EulerCell n :=
    Vector.ofFn fun i => state[i.val]!
  let indices := Indexed2D.cellIndex records topology
  let withTraces {T : Type} (u : Values EulerCell n)
      (consume : Fixed2D.Trace records topology EulerCell → T) : T :=
    CartesianEuler.withTraces records topology model reconstruction stencil u consume
  let rate (area : Area Float) (left right : EulerCell) : Option Float :=
    if valid left && valid right then some (model.speed area left right) else none
  ⟨valid, "inadmissible Euler state",
      fun state =>
        let u := field state
        let ext := exterior u
        withTraces u (fun traces =>
          let pair := facePair (m := mesh) (fun (_ : Unit) _ tag _ => ext[tag]) () traces
          cellRateMaximum (m := mesh) indices 2 Float.isFinite rate pair),
      fun dt state =>
        let u := field state
        let (inside, outside) := withTraces u (fun traces =>
          Fixed2D.faceArrays records topology flux traces (exterior u))
        (Fixed2D.advanceFromTransfers records topology model 1 dt u inside outside).toArray,
      fun a u b v => Array.zipWith (fun x y => model.add (model.scale a x) (model.scale b y)) u v,
      "invalid Rusanov face speed", none⟩

open FV1DDriver CaseFile.Planar in
private def indexedEulerRun (c : CaseFile.Indexed.Case) (control : CaseFile.Time)
    (gamma : Float) (input : Values (Euler.State Float) c.records.cells.size)
    (dump : Bool) (output : Option RunOutput.Options) (args : List String) : IO UInt32 := do
  let records := c.mesh
  let initial := input.toArray.map eulerCell
  let model := eulerCellModel gamma
  let flux := rusanov model (1 / 2)
  let physics := eulerPhysics records (indexedTopology c.records) gamma (CaseFile.Indexed.copyOwner records)
  let schedule := match control.stop with
    | .steps n => Schedule.fixedSteps n
    | .finalTime t => if control.policy == "adaptive" then .adaptive t else .fixedTime t
  let options : NumericalOptions := ⟨control.cfl, control.cflMax, .forwardEuler, schedule⟩
  let fail (msg : String) : IO UInt32 := do
    IO.eprintln s!"fv2d: {msg}"
    return 2
  -- cellRateMaximum already normalizes by cell volume, so the shared driver uses scale one.
  let plan ← match planRun options 1 physics initial with
    | .ok plan => pure plan
    | .error msg => return ← fail msg
  let coords := CaseFile.Planar.eulerCoordinates
  let rows := Array.map coords
  let amount := fun (state : Array EulerCell) =>
    Fin.foldl c.records.cells.size (fun acc i =>
      model.add acc (model.scale records.volume[i] state[i.val]!)) model.zero
  let boundaryRate := fun (state : Array EulerCell) =>
    records.boundary.toArray.foldl (fun acc (i, area) =>
      let u := state[i.val]!
      model.add acc (flux area u u)) model.zero
  let writer ← output.mapM fun opts => do
    let cells := c.records.cells.map fun cell =>
      { x := cell.center.1, y := cell.center.2, measure := cell.volume, vertices := cell.vertices.toList }
    let out ← RunOutput.start opts cells CaseFile.Indexed.eulerComponents (rows initial) [
      ("executable", toJson "fv2d"), ("model", toJson "euler"), ("arguments", toJson args),
      ("flux", toJson "rusanov"), ("reconstruction", toJson "first-order"), ("limiter", .null),
      ("time_integrator", toJson "forward-euler"), ("cfl_limit", RunOutput.number options.cfl),
      ("timestep_policy", toJson schedule.name),
      ("parameters", Json.mkObj [("gamma", RunOutput.number gamma), ("cfl", RunOutput.number options.cfl),
        ("cfl_max", RunOutput.number options.cflMax),
        ("final_time", schedule.target.elim Json.null RunOutput.number), ("steps_planned", toJson plan.count)]),
      ("mesh", Json.mkObj [("dimension", toJson (2 : Nat)), ("cells", toJson c.records.cells.size),
        ("kind", toJson c.name), ("boundary", toJson "copy-owner")])]
    out.sample 0 0 0 (rows initial) (some options.cfl) none
    return out
  let lastBoundary ← IO.mkRef model.zero
  let (steps, time, finalState, summary) ← match ← evolve physics options plan 1 initial (fun saved => do
    let boundary := boundaryRate saved.input
    lastBoundary.set boundary
    if let some out := writer then
      out.sample saved.number saved.time saved.dt (rows saved.output) (some options.cfl)
        (some saved.cfl) saved.final (coords boundary)
      out.diagnostics.flush) with
    | .ok result => pure result
    | .error msg => return ← fail msg
  if let some out := writer then
    let info := Json.mkObj [("max_stage_cfl", RunOutput.number summary.maximum),
      ("stage_cfl_above_planned", toJson summary.abovePlanned)]
    { out with metadata := out.metadata ++ [("run_summary", info)] }.finish steps time
  line "before" (coords (amount initial))
  line "boundary" (coords (← lastBoundary.get))
  line "after" (coords (amount finalState))
  IO.println s!"steps {steps} time {sci time}"
  if dump then
    for q in finalState do line "cell" (coords q)
  return 0

open FV1DDriver in
private def indexedBurgersRun (c : CaseFile.Indexed.Case)
    (u : Values Float c.records.cells.size) (exterior : Values Float c.records.boundaries.size)
    (dump : Bool) (output : Option RunOutput.Options) (args : List String) : IO UInt32 := do
  let records := c.mesh
  let topology := indexedTopology c.records
  let flux := c.flux.getD .rusanov
  let physics := FV2Driver.indexedBurgersPhysics records topology flux exterior
  let transfer := FV2Driver.selectedBurgersTransfer flux
  let initial := u.toArray
  let (options, explicitPlan) : NumericalOptions × Option Plan := match c.time with
    | .benchmark dt n => (⟨1, 1, .forwardEuler, .fixedSteps n⟩, some ⟨some n, some dt⟩)
    | .cfl control =>
      let schedule := match control.stop with
        | .steps n => Schedule.fixedSteps n
        | .finalTime t => if control.policy == "adaptive" then .adaptive t else .fixedTime t
      (⟨control.cfl, control.cflMax, .forwardEuler, schedule⟩, none)
  let fail (msg : String) : IO UInt32 := do
    IO.eprintln s!"fv2d: {msg.replace "--final-time" "time.final_time"}"
    return 2
  let plan ← match explicitPlan with
    | some plan => pure plan
    | none => match planRun options 1 physics initial with
      | .ok plan => pure plan
      | .error msg => return ← fail msg
  let claims := if flux == .hll then burgersHLLClaims else ["BLK-HLLX-DRIVER", "BLK-INST", "BLK-PATH"]
  let reason := if flux == .hll then burgersHLLCertificateReason else "unsupported-indexed-burgers"
  let status := RunOutput.e1Status "unavailable" reason
  let rows (state : Array Float) := state.map fun q => [q]
  let amount (state : Array Float) :=
    Fin.foldl c.records.cells.size (fun acc i => acc + records.volume[i] * state[i.val]!) 0
  let enterBoundary (state : Array Float) :=
    Fin.foldl c.records.boundaries.size (fun accumulated face =>
      let (owner, area) := records.boundary[face]
      accumulated + transfer area state[owner.val]! exterior[face]) 0
  let writer ← output.mapM fun opts => do
    let cells := c.records.cells.map fun cell =>
      { x := cell.center.1, y := cell.center.2, measure := cell.volume, vertices := cell.vertices.toList }
    let out ← RunOutput.start opts cells ["u"] (rows initial) [
      ("executable", toJson "fv2d"), ("model", toJson "burgers"), ("arguments", toJson args),
      ("flux", toJson flux.name), ("reconstruction", toJson "first-order"), ("limiter", .null),
      ("time_integrator", toJson "forward-euler"), ("cfl_limit", RunOutput.number options.cfl),
      ("timestep_policy", toJson (if explicitPlan.isSome then "fixed-benchmark-step" else options.schedule.name)),
      ("exact_real_refinement", toJson claims),
      ("parameters", Json.mkObj [("cfl", RunOutput.number options.cfl),
        ("cfl_max", RunOutput.number options.cflMax),
        ("final_time", options.schedule.target.elim Json.null RunOutput.number),
        ("steps_planned", toJson plan.count)]),
      ("mesh", Json.mkObj [("dimension", toJson (2 : Nat)), ("cells", toJson c.records.cells.size),
        ("kind", toJson c.name), ("boundary", toJson "prescribed")])]
    out.sample 0 0 0 (rows initial) (some options.cfl) none
    return out
  let lastBoundary ← IO.mkRef (0 : Float)
  let lastInput ← IO.mkRef (none : Option (Float × Array Float))
  let result ← evolve physics options plan 1 initial fun saved => do
    let boundary := enterBoundary saved.input
    lastBoundary.set boundary
    if dump && saved.final then lastInput.set (some (saved.dt, saved.input))
    if let some out := writer then
      out.sample saved.number saved.time saved.dt (rows saved.output) (some options.cfl)
        (some saved.cfl) saved.final [boundary]
      out.diagnostics.flush
  let (steps, time, finalState, summary) ← match result with
    | .ok result => pure result
    | .error msg => return ← fail msg
  if let some out := writer then
    let info := Json.mkObj [("max_stage_cfl", RunOutput.number summary.maximum),
      ("stage_cfl_above_planned", toJson summary.abovePlanned)]
    { out with metadata := out.metadata ++ [("run_summary", info)] }.finish steps time none status status
  line "before" [amount initial]
  line "boundary" [← lastBoundary.get]
  line "after" [amount finalState]
  IO.println s!"steps {steps} time {sci time}"
  if dump then
    if let some (dt, input) ← lastInput.get then
      let (_, inside, _) := FV2Driver.selectedBurgersStep records topology flux exterior dt input
      for q in inside.toArray do line "face" [q]
    for q in finalState do line "cell" [q]
  return 0

private def indexedRun (c : CaseFile.Indexed.Case) (dump : Bool)
    (output : Option RunOutput.Options) (args : List String) : IO UInt32 := do
  match c.input with
  | .burgers u ext => return ← indexedBurgersRun c u ext dump output args
  | .scalar velocity u ext =>
    let .benchmark dt steps := c.time
      | throw (IO.userError "$.time: CFL-controlled indexed runs require Euler")
    let operations := Periodic2D.advectionModel velocity
    let flux := CFDLean.Exec.FV.upwind (PeriodicMUSCL.dotPair velocity)
    report2d c dt steps operations (fun topology =>
      Fixed2D.firstOrderStep c.mesh topology operations (scalarComponents Float) flux 1 dt)
      (fun a => [a]) u (fun _ => ext) Float.isFinite dump output "scalar" args
      [("velocity", toJson [RunOutput.number velocity.1, RunOutput.number velocity.2])] ["u"]
  | .euler gamma u =>
    if let .cfl options := c.time then return ← indexedEulerRun c options gamma u dump output args
    let .benchmark dt steps := c.time
      | throw (IO.userError "$.time: expected a benchmark step")
    let valid := CaseFile.Indexed.admissible gamma
    let operations := Fixed2D.eulerModel gamma Float.abs Float.sqrt max (fun u => valid u = true) valid
    let flux := Fixed2D.eulerTransfer gamma Float.abs Float.sqrt max (fun u => valid u = true) valid
    report2d c dt steps operations (fun topology =>
      Fixed2D.firstOrderStepStored c.mesh topology operations (conservedComponents Float 4) flux 1 dt)
      CaseFile.Indexed.eulerCoordinates u (CaseFile.Indexed.copyOwner c.mesh) (CaseFile.Indexed.admissible gamma)
      dump output "euler" args [("gamma", RunOutput.number gamma)] CaseFile.Indexed.eulerComponents
  return 0

private def usage : String :=
  "usage: fv2d --case FILE [--cells N] [--snapshot-every K] [--dump] [--output DIR] [--md64-trace FILE | --md64-timesteps FILE]"

private def retiredOptions : List (String × String) :=
  [("--n", "mesh.cells"), ("--shear", "mesh.shear"), ("--recon", "scheme.reconstruction"),
   ("--limiter", "scheme.limiter"), ("--time", "time.integrator"), ("--final-time", "time.final_time"),
   ("--cfl", "time.cfl")]

private def retiredMessage (flag key : String) : String :=
  s!"{flag} was retired; set {key} in the case file (docs/guides/case-files.md)"

private def retiredArgument : List String → Option String
  | [] => none
  | arg :: rest =>
    let flag := (arg.splitOn "=").headD arg
    if let some key := retiredOptions.lookup flag then some (retiredMessage flag key)
    else if (arg == "--mesh" && (rest.head?).any (["cartesian", "sheared"].contains ·)) ||
        ["--mesh=cartesian", "--mesh=sheared"].contains arg then
      some (retiredMessage "--mesh" "mesh.kind and mesh.shear")
    else retiredArgument rest

private def parseCaseArgs : List String → Option String → Option Nat → Bool →
    Except String (String × Option Nat × Bool)
  | [], some file, cells, dump => .ok (file, cells, dump)
  | [], none, _, _ => .error "--case needs a file"
  | "--case" :: file :: rest, none, cells, dump =>
    if file.startsWith "--" then .error "--case needs a file"
    else parseCaseArgs rest (some file) cells dump
  | ["--case"], _, _, _ => .error "--case needs a file"
  | "--case" :: _, some _, _, _ => .error "specify --case only once"
  | "--cells" :: value :: rest, file, none, dump =>
    if let some n := value.toNat? then
      if n < 2 then .error "--cells needs an integer >= 2"
      else if n * n > CaseFile.maxCells then .error s!"--cells squared must be at most {CaseFile.maxCells}"
      else parseCaseArgs rest file (some n) dump
    else .error "--cells needs an integer >= 2"
  | ["--cells"], _, _, _ => .error "--cells needs an integer >= 2"
  | "--cells" :: _, _, some _, _ => .error "specify --cells only once"
  | "--dump" :: rest, file, cells, _ => parseCaseArgs rest file cells true
  | arg :: _, _, _, _ => .error s!"unexpected case argument '{arg}'"

/-- The case route supplies the once-validated binary64 logical speed. -/
def FV2Driver.physics {n : Nat} (mode : PeriodicMUSCL.Mode) (r : CaseFile.Planar.Resolved n)
    (shear : Float) (velocity : Area Float) (speed : Float) : FV1DDriver.Physics Float :=
  let radius := constantCellRateMaximum (fun _ => true) speed
  periodicPhysics (Periodic2D.advectionModel velocity)
    (CFDLean.Exec.FV.upwind (PeriodicMUSCL.dotPair velocity)) mode r shear
    (fun _ _ => radius)

private structure PeriodicExecution (S : Type) where
  physics : FV1DDriver.Physics S
  scale : Float
  states : CaseFile.Planar.Sampled → Option (Array S)
  coords : S → List Float
  components : List String
  model : String
  flux : String
  parameters : List (String × Json)
  claims : List String

@[instance_reducible] private def wenoOfNat (k : Nat) : OfNat Float k :=
  inferInstance

-- The current Cartesian WENO formulas use numerals up to 80. The table stores
-- the usual Float conversion and the fallback covers any larger numeral.
private def wenoFloatLiterals : Vector Float 81 :=
  Vector.ofFn fun k => Float.ofNat k.val

@[instance_reducible] private def cachedWenoOfNat (k : Nat) : OfNat Float k :=
  if h : k < 81 then ⟨wenoFloatLiterals[k]⟩ else inferInstance

@[csimp] private theorem wenoOfNat_compiled : wenoOfNat = cachedWenoOfNat := by
  funext k
  by_cases h : k < 81
  · simp only [cachedWenoOfNat, h, ↓reduceDIte, wenoFloatLiterals, Vector.getElem_ofFn]
    rfl
  · simp only [cachedWenoOfNat, h, ↓reduceDIte]
    rfl

/-- The native three-node face rule, using the same decoded weights and operation order as the run. -/
def FV2Driver.periodicWenoQuadrature : CartesianWeno.Quadrature Float :=
  let gauss := CaseFile.gaussRule 3
  Vector.ofFn fun i =>
    let (node, weight) := gauss[i.val]!
    (node / 2, weight / 2)

private def burgersWenoBranches {n : Nat} (r : CaseFile.Planar.Resolved n) (epsilon : Float)
    (state : Array Float) : Except String Json := do
  let grid := r.grid.mesh
  let rule := FV2Driver.periodicWenoQuadrature
  let components := scalarComponents Float
  let field := Vector.ofFn fun i : Fin (n * n) => state[i.val]!
  let normal := @CartesianWeno.normalTraces Float Float n inferInstance wenoOfNat grid components epsilon field
  let valid (u : Fin (2 * (n * n)) → Float) (f : Fin (2 * (n * n))) :=
    (@CartesianWeno.sideCandidates Float Float n inferInstance wenoOfNat components epsilon rule u f).toArray.all Float.isFinite
  for f in List.finRange (2 * (n * n)) do
    unless valid (fun i => normal[i].1) f && valid (fun i => normal[i].2) f do throw "branch-mismatch"
  return toJson "all-weno-points-used"

private def burgersVanLeerBranches (n : Nat) (state : Array Float) : Except String Json :=
  let check (f : Fin (2 * (n * n))) :=
    let cell := (CFDLean.PeriodicMesh2D.faceIndex n).symm f
    let owner := CFDLean.PeriodicMesh2D.cellIndex n cell.2
    let (before, after) := Reconstruction2D.directionalNeighbors owner f
    let a := state[owner.val]! - state[before.val]!
    let b := state[after.val]! - state[owner.val]!
    CFDLean.Exec.ScalarSign.isPos (a * b)
  .ok (toJson (Array.ofFn check))

private def periodicWenoPhysics {n : Nat} {S : Type} [Inhabited S] (r : CaseFile.Planar.Resolved n)
    (model : Model Float (Area Float) S) (coordinates : Components Float S)
    (flux : NumericalTransfer (Area Float) S) (epsilon : Float) :
    (physics : FV1DDriver.Physics S) × FV1DDriver.LegacyPreparation physics :=
  let records := r.grid.mesh
  let topology := Periodic2D.generatedTopology n Nat.toFloat 0
  let mesh := Indexed2D.mesh records topology
  let indices := Indexed2D.cellIndex records topology
  let quadrature := FV2Driver.periodicWenoQuadrature
  let field (state : Array S) : Values S (n * n) := Vector.ofFn fun i => state[i.val]!
  let samples := @CartesianWeno.faceSamples Float S n inferInstance wenoOfNat records coordinates
    model.testAdmissible epsilon quadrature
  let radius (face : Values (Vector S 3 × Vector S 3) (2 * (n * n))) :=
    let pairs : mesh.Face → Vector S 3 × Vector S 3 := fun f =>
      match f with
      | .inl i => face[i]
      | .inr tag => tag.elim0
    cellRateMaximum (m := mesh) indices 2 Float.isFinite (CartesianWeno.faceRate model Float.isFinite) pairs
  let forward (u : Values S (n * n)) (face : Values (Vector S 3 × Vector S 3) (2 * (n * n))) (dt : Float) :=
    (CartesianWeno.advanceFromSamples records topology model flux quadrature dt u face).toArray
  let physics : FV1DDriver.Physics S :=
    ⟨model.testAdmissible, "inadmissible periodic WENO state",
      fun state => radius (samples (field state)),
      fun dt state =>
        let u := field state
        forward u (samples u) dt,
      fun a u b v => Array.zipWith (fun x y => model.add (model.scale a x) (model.scale b y)) u v,
      "invalid Rusanov face speed", none⟩
  ⟨physics, {
    evaluate := fun state =>
      let u := field state
      let face := samples u
      (radius face, forward u face)
    radius_eq := fun _ => rfl
    forward_eq := fun _ _ => rfl }⟩

/-- The ordinary Burgers WENO path uses the finite-word side check. -/
def FV2Driver.burgersWenoPhysics {n : Nat} (r : CaseFile.Planar.Resolved n) (epsilon : Float) :
    (physics : FV1DDriver.Physics Float) × FV1DDriver.LegacyPreparation physics :=
  let model : Model Float (Area Float) Float := { Periodic2D.burgersModel with
    admissible := fun u => u.isFinite = true, testAdmissible := Float.isFinite }
  periodicWenoPhysics r model (scalarComponents Float) Periodic2D.burgersTransfer epsilon

theorem FV2Driver.burgersCartesian_firstOrder_eq_native {n : Nat}
    (r : CaseFile.Planar.Resolved n) (q epsilon dt : Float) (u : Array Float) :
    (FV2Driver.burgersPhysics .first r 0 q).fe dt u =
      (CartesianBurgers.forward r.grid.mesh (Periodic2D.generatedTopology n Nat.toFloat 0) r.seam
        .firstOrder Float.isFinite epsilon FV2Driver.periodicWenoQuadrature dt
        (Vector.ofFn fun i => u[i.val]!)).toArray := rfl

theorem FV2Driver.burgersCartesian_muscl_eq_native {n : Nat}
    (r : CaseFile.Planar.Resolved n) (q epsilon dt : Float) (u : Array Float) :
    (FV2Driver.directionalBurgersPhysics .vanLeer r q).fe dt u =
      (CartesianBurgers.forward r.grid.mesh (Periodic2D.generatedTopology n Nat.toFloat 0) r.seam
        .vanLeer Float.isFinite epsilon FV2Driver.periodicWenoQuadrature dt
        (Vector.ofFn fun i => u[i.val]!)).toArray := rfl

theorem FV2Driver.burgersCartesian_weno_eq_native {n : Nat}
    (r : CaseFile.Planar.Resolved n) (epsilon dt : Float) (u : Array Float) :
    (FV2Driver.burgersWenoPhysics r epsilon).1.fe dt u =
      (CartesianBurgers.forward r.grid.mesh (Periodic2D.generatedTopology n Nat.toFloat 0) r.seam
        .weno Float.isFinite epsilon FV2Driver.periodicWenoQuadrature dt
        (Vector.ofFn fun i => u[i.val]!)).toArray := by
  rw [CartesianBurgers.forward_eq_shared]
  rfl

theorem FV2Driver.burgersCartesian_weno_prepared_eq_native {n : Nat}
    (r : CaseFile.Planar.Resolved n) (epsilon dt : Float) (u : Array Float) :
    ((FV2Driver.burgersWenoPhysics r epsilon).2.evaluate u).2 dt =
      (FV2Driver.burgersWenoPhysics r epsilon).1.fe dt u :=
  (FV2Driver.burgersWenoPhysics r epsilon).2.forward_eq u dt

/-- Same coordinates and admissibility callback as the ordinary prepared Euler WENO route. -/
def FV2Driver.eulerWenoPhysics {n : Nat} (r : CaseFile.Planar.Resolved n) (gamma epsilon : Float) :
    (physics : FV1DDriver.Physics CaseFile.Planar.EulerCell) × FV1DDriver.LegacyPreparation physics :=
  let model := eulerCellModel gamma
  periodicWenoPhysics r model (CartesianEuler.components Float) (rusanov model (1 / 2)) epsilon

def FV2Driver.eulerCartesianForward {n : Nat} (r : CaseFile.Planar.Resolved n)
    (method : CartesianEuler.Method) (gamma epsilon dt : Float) (u : Array CaseFile.Planar.EulerCell) :
    Array CaseFile.Planar.EulerCell :=
  (@CartesianEuler.forward Float inferInstance wenoOfNat n inferInstance r.grid.mesh
    (Periodic2D.generatedTopology n Nat.toFloat 0) r.seam method (eulerCellModel gamma)
    epsilon FV2Driver.periodicWenoQuadrature dt (Vector.ofFn fun i => u[i.val]!)).toArray

theorem FV2Driver.eulerCartesian_firstOrder_eq_native {n : Nat} (r : CaseFile.Planar.Resolved n)
    (gamma epsilon dt : Float) (u : Array CaseFile.Planar.EulerCell) :
    (eulerPhysics r.grid.mesh (Periodic2D.generatedTopology n Nat.toFloat 0) gamma
      (fun _ => Vector.ofFn Fin.elim0) none (Reconstruction2D.stencilCells r.seam)).fe dt u =
      FV2Driver.eulerCartesianForward r .firstOrder gamma epsilon dt u := rfl

theorem FV2Driver.eulerCartesian_muscl_eq_native {n : Nat} (r : CaseFile.Planar.Resolved n)
    (gamma epsilon dt : Float) (u : Array CaseFile.Planar.EulerCell) :
    let topology := Periodic2D.generatedTopology n Nat.toFloat 0
    (eulerPhysics r.grid.mesh topology gamma (fun _ => Vector.ofFn Fin.elim0)
      (some (Reconstruction2D.directional r.grid.mesh topology .vanLeer))
      (Reconstruction2D.stencilCells r.seam)).fe dt u =
      FV2Driver.eulerCartesianForward r .vanLeer gamma epsilon dt u := rfl

theorem FV2Driver.eulerCartesian_weno_eq_native {n : Nat} (r : CaseFile.Planar.Resolved n)
    (gamma epsilon dt : Float) (u : Array CaseFile.Planar.EulerCell) :
    (FV2Driver.eulerWenoPhysics r gamma epsilon).1.fe dt u =
      FV2Driver.eulerCartesianForward r .weno gamma epsilon dt u := rfl

theorem FV2Driver.eulerCartesian_weno_prepared_eq_native {n : Nat} (r : CaseFile.Planar.Resolved n)
    (gamma epsilon dt : Float) (u : Array CaseFile.Planar.EulerCell) :
    ((FV2Driver.eulerWenoPhysics r gamma epsilon).2.evaluate u).2 dt =
      FV2Driver.eulerCartesianForward r .weno gamma epsilon dt u :=
  (FV2Driver.eulerWenoPhysics r gamma epsilon).2.forward_eq u dt

private def eulerCartesianBranchReport {n : Nat} (r : CaseFile.Planar.Resolved n) (method : CartesianEuler.Method)
    (gamma epsilon : Float) (state : Array CaseFile.Planar.EulerCell) : Except String Json :=
  .ok (@eulerCartesianBranches Float n inferInstance inferInstance wenoOfNat r.grid.mesh
    (Periodic2D.generatedTopology n Nat.toFloat 0) r.seam method (eulerCellModel gamma)
    epsilon FV2Driver.periodicWenoQuadrature (Vector.ofFn fun i => state[i.val]!))

private def periodicInvariantPhysics {n : Nat} {S : Type} [Inhabited S]
    (r : CaseFile.Planar.Resolved n) (scheme : CaseFile.Reconstruction)
    (model : Model Float (Area Float) S) (coordinates : Components Float S)
    (flux : NumericalTransfer (Area Float) S) (rate : Area Float → S → S → Float)
    (policy : HighOrderNative.Policy S) :
    FV1DDriver.Physics S :=
  let records := r.grid.mesh
  let topology := Periodic2D.generatedTopology n Nat.toFloat 0
  let mesh := Indexed2D.mesh records topology
  let indices := Indexed2D.cellIndex records topology
  let cellIndex := CFDLean.PeriodicMesh2D.cellIndex n
  let faceIndex := CFDLean.PeriodicMesh2D.faceIndex n
  let gauss := CaseFile.gaussRule 3
  let quadrature : CartesianWeno.Quadrature Float := Vector.ofFn fun i =>
    let (node, weight) := gauss[i.val]!
    (node / 2, weight / 2)
  let epsilon := match scheme with | .weno e => some e | _ => none
  let qCount := if epsilon.isSome then 3 else 1
  let multipliers := if epsilon.isSome then quadrature.toArray.map Prod.snd else #[1]
  let field (state : Array S) : Values S (n * n) := Vector.ofFn fun i => state[i.val]!
  let layout : HighOrderNative.Layout (Area Float) :=
    { faces := Array.ofFn fun f : Fin (2 * (n * n)) =>
        let inside := records.interior[f]
        ⟨inside.owner.val, inside.neighbor.val, (faceIndex.symm f).1.val, inside.area⟩
      lines := fun cell =>
        if bound : cell < n * n then
          let label := cellIndex.symm ⟨cell, bound⟩
          (Array.ofFn fun direction : Fin 2 =>
            let incoming := faceIndex (direction, (CFDLean.PeriodicMesh2D.neighbor direction).symm label)
            let outgoing := faceIndex (direction, label)
            (Array.range qCount).map fun q => (⟨incoming.val, outgoing.val, q⟩ : HighOrderNative.Line)).flatten
        else #[]
      volume := fun cell => records.volume.toArray[cell]!
      multipliers
      lobatto := epsilon.isSome }
  let rawLinear (u : Values S (n * n)) (reconstruction : ScalarReconstruction mesh) :
      Array (Array (S × S)) :=
    let traces := liftCells (m := mesh) { model with testAdmissible := fun _ => true, variableMap := none }
      coordinates reconstruction (Reconstruction2D.stencilCells r.seam) u.get
    let lookup := traces.get indices (Indexed2D.incidenceIndex records topology)
    Array.ofFn fun f : Fin (2 * (n * n)) =>
      #[facePair (m := mesh) (fun (_ : Unit) _ tag _ => Fin.elim0 tag) () lookup (.inl f)]
  let raw (u : Values S (n * n)) : Array (Array (S × S)) × Option (Array (Array (S × S))) :=
    let centered := Reconstruction2D.reconstruct records topology r.seam .musclNone 1
    match scheme with
    | .weno e =>
      let points := @CartesianWeno.faceSamples Float S n inferInstance wenoOfNat records coordinates
        (fun _ => true) e quadrature u
      (points.toArray.map fun (l, r) => Array.ofFn fun j : Fin 3 => (l[j], r[j]), none)
    | .muscl "barth-jespersen" =>
      (rawLinear u (Reconstruction2D.reconstruct records topology r.seam .musclBJ 1), some (rawLinear u centered))
    | .muscl name => match limiterOfName? name with
      | some .none | none => (rawLinear u centered, none)
      | some limiter =>
        (rawLinear u (Reconstruction2D.directional records topology limiter),
          some (rawLinear u (Reconstruction2D.directional records topology .none)))
    | .firstOrder => (rawLinear u firstOrder, none)
  FV1DDriver.nativeHighOrderPhysics policy
    (fun a l b r => Array.zipWith (fun x y => model.add (model.scale a x) (model.scale b y)) l r)
    (fun state =>
      let u := field state
      let lines := epsilon.map fun e => Array.ofFn fun cell : Fin (n * n) =>
        (@CartesianWeno.lineMeans Float S n inferInstance wenoOfNat coordinates e quadrature u true cell,
          @CartesianWeno.lineMeans Float S n inferInstance wenoOfNat coordinates e quadrature u false cell)
      let lineMean (cell direction : Nat) (line : HighOrderNative.Line) :=
        if let some means := lines then
          let (x, y) := means[cell]!
          let values := if direction / qCount == 0 then x else y
          values.toArray[line.node]!
        else state[cell]!
      let advance dt (ts : Array S) :=
        (Fixed2D.advanceFromTransfers records topology model 1 dt u
          (Vector.ofFn fun j => ts[j.val]!) (Vector.ofFn Fin.elim0)).toArray
      let integrate (area : Area Float) (pair : Nat → S × S) :=
        if epsilon.isSome then
          let left := Vector.ofFn fun j : Fin 3 => (pair j.val).1
          let right := Vector.ofFn fun j : Fin 3 => (pair j.val).2
          CartesianWeno.integrate model flux quadrature area left right
        else
          let states := pair 0
          flux area states.1 states.2
      let (pairs, unlimited) := raw u
      HighOrderNative.prepare layout coordinates policy rate integrate state pairs unlimited lineMean advance)

open FV1DDriver in
private def runPeriodicModel {n : Nat} {S : Type}
    (f6 : Option (Contracts.LongHorizon.CaseSettings × Contracts.LongHorizon.Command))
    (c : CaseFile.Planar.Case) (r : CaseFile.Planar.Resolved n)
    (execution : PeriodicExecution S)
    (caseJson : Json) (dump : Bool) (output : Option RunOutput.Options) (args : List String)
    (legacyPrepare : Option (LegacyPreparation execution.physics) := none)
    (nativeTrace : Option NativeCapture.Request := none)
    (nativeBranch : Array S → Except String Json := fun _ => .ok .null) : IO UInt32 := do
  let fail (code : UInt32) (msg : String) : IO UInt32 := do
    IO.eprintln s!"fv2d: {msg}"
    return code
  let q := CaseFile.Planar.spacing n
  let (spatial, limiter) := match c.scheme with
    | .muscl l => ("muscl", toJson l)
    | .weno _ => ("weno-js5", Json.null)
    | .firstOrder => ("first-order", Json.null)
  let integrator : CFDLean.Exec.FV1D.TimeIntegrator := match c.time.integrator with
    | "fe" => .forwardEuler
    | "ssprk2" => .ssprk2
    | _ => .ssprk3
  let schedule : Schedule := match c.time.stop, c.time.policy with
    | .steps k, _ => .fixedSteps k
    | .finalTime t, "adaptive" => .adaptive t
    | .finalTime t, _ => .fixedTime t
  let options : NumericalOptions := ⟨c.time.cfl, c.time.cflMax, integrator, schedule⟩
  let some initial := execution.states r.initial | return ← fail 1 "initial state does not match model"
  let plan ← match planRun options execution.scale execution.physics initial with
    | .ok plan => pure plan
    | .error msg => return ← fail 2 (msg.replace "--final-time" "time.final_time")
  let plannedFinal := match schedule, plan.dt with
    | .fixedSteps k, some dt => k.toFloat * dt
    | .fixedSteps _, none => 0
    | .fixedTime t, _ | .adaptive t, _ => t
  let nativeMetadata (_ : Unit) :=
    let word := CaseFile.word
    let qrule := FV2Driver.periodicWenoQuadrature
    let wenoWords := match c.scheme with
      | .weno epsilon => [
        ("weno_epsilon_word", toJson (word epsilon)),
        ("weno_numeral_words", toJson (wenoFloatLiterals.toArray.map word)),
        ("quadrature_words", toJson (qrule.toArray.map fun (x, w) => [word x, word w]))]
      | _ => []
    let gasWords := match c.model with
      | .euler gamma => [("gamma_word", toJson (word gamma))]
      | _ => []
    [
      ("driver", toJson "fv2d"), ("model", toJson execution.model), ("flux", toJson execution.flux),
      ("reconstruction", toJson spatial), ("limiter", limiter),
      ("integrator", toJson (integratorName integrator)), ("timestep_policy", toJson schedule.name),
      ("guard", toJson "fv1d-observeLegacyCfl"), ("prepared", toJson legacyPrepare.isSome),
      ("components", toJson execution.components), ("n", toJson n),
      ("target_word", toJson (schedule.target.map word)), ("cfl_word", toJson (word c.time.cfl)),
      ("cfl_max_word", toJson (word c.time.cflMax)), ("case_sha256", (caseJson.getObjVal? "sha256").toOption.getD .null),
      ("shear_word", toJson (word c.shear)), ("spacing_word", toJson (word q)),
      ("volume_words", toJson (r.grid.mesh.volume.toArray.map word)),
      ("area_words", toJson (r.grid.mesh.interior.toArray.map fun face => [word face.area.1, word face.area.2])),
      ("face_owners", toJson (r.grid.mesh.interior.toArray.map fun face => face.owner.val)),
      ("face_neighbors", toJson (r.grid.mesh.interior.toArray.map fun face => face.neighbor.val))]
      ++ wenoWords ++ gasWords
  if let some (settings, command) := f6 then
    let digest ← match (caseJson.getObjVal? "sha256").bind Json.getStr? with
      | .ok value => pure value
      | .error _ => return ← Contracts.LongHorizon.rejectNative "case-identity"
    return ← Contracts.LongHorizon.runCaptureCommand
      ⟨execution.physics, options, execution.scale, initial, execution.coords, nativeBranch,
        legacyPrepare, digest, Json.mkObj (nativeMetadata ())⟩ settings command
  let capture ← nativeTrace.mapM fun recording =>
    NativeCapture.start recording execution.physics execution.scale execution.coords initial
      (nativeMetadata ()) nativeBranch
  let exact ← match CaseFile.Planar.reference c r (some plannedFinal) with
    | .ok (some values) =>
      let some state := execution.states values | return ← fail 1 "reference state does not match model"
      pure (some state)
    | .ok none => pure none
    | .error msg => return ← fail 1 s!"{msg} (at the planned final time {sci plannedFinal})"
  let rows := Array.map execution.coords
  let zero := execution.components.map (fun _ => 0.0)
  let cells := r.grid.centers.toArray.mapIdx fun i (x, y) =>
    ({ x, y, measure := q * q, vertices := r.vertices[i]! } : RunOutput.Cell)
  let writer ← output.mapM fun opts => do
    let out ← RunOutput.start opts cells execution.components (rows initial) [
      ("executable", toJson "fv2d"), ("model", toJson execution.model), ("arguments", toJson args),
      ("flux", toJson execution.flux), ("reconstruction", toJson spatial), ("limiter", limiter),
      ("time_integrator", toJson (integratorName integrator)), ("cfl_limit", RunOutput.number options.cfl),
      ("timestep_policy", toJson schedule.name), ("case", caseJson), ("exact_real_refinement", toJson execution.claims),
      ("parameters", Json.mkObj (execution.parameters ++ [("cfl", RunOutput.number options.cfl), ("cfl_max", RunOutput.number options.cflMax),
        ("final_time", schedule.target.elim Json.null RunOutput.number), ("steps_planned", toJson plan.count)])),
      ("mesh", Json.mkObj [("dimension", toJson (2 : Nat)), ("kind", toJson "periodic-2d"),
        ("boundary", toJson "periodic"), ("cells", toJson (n * n)), ("n", toJson n),
        ("shear", RunOutput.number c.shear), ("edge_scale", RunOutput.number (Float.sqrt r.grid.scaleSquared))])]
    out.sample 0 0 0 (rows initial) (some options.cfl) none false zero
    out.diagnostics.flush
    pure out
  let (steps, time, state, summary) ← match ← evolveWithLegacyPreparation execution.physics options plan execution.scale initial (fun saved => do
      if let some trace := capture then trace.observe saved
      if let some out := writer then
        out.sample saved.number saved.time saved.dt (rows saved.output) (some options.cfl) (some saved.cfl)
          saved.final zero
        out.diagnostics.flush) legacyPrepare with
    | .ok result => pure result
    | .error msg => return ← fail 2 msg
  if let some trace := capture then
    try trace.finish steps time state catch err => return ← fail 2 (toString err)
  if let some out := writer then
    let info := Json.mkObj ([("max_stage_cfl", RunOutput.number summary.maximum),
      ("stage_cfl_above_planned", toJson summary.abovePlanned)] ++
      c.invariantDomain.toList.flatMap (fun _ => [("scaled_cell_stages", toJson summary.scaledCells),
        ("muscl_limited_cell_stages", toJson summary.limitedCells)]))
    let out := { out with metadata := out.metadata ++ [("run_summary", info)] }
    if let some mode := c.invariantDomain then
      let reason := CaseFile.InvariantDomain.certificateReason
      let status := RunOutput.e1Status "unavailable" reason
      let verdict := Json.mkObj status
      let out := { out with metadata := out.metadata ++ [
        ("invariant_domain", toJson mode.mode), ("guarantees", verdict)] ++
        (out.options.interval.toList.map fun _ => ("interval_trajectory_certification", verdict)) ++
        (out.options.eulerInterval.toList.map fun _ => ("euler_interval_trajectory_certification", verdict)) }
      out.finish steps time (exact.map rows) status status
    else if execution.flux == "hll" then
      let status := RunOutput.e1Status "unavailable" burgersHLLCertificateReason
      out.finish steps time (exact.map rows) status status
    else
      out.finish steps time (exact.map rows)
  if summary.abovePlanned > 0 then
    IO.eprintln s!"fv2d: warning: stage CFL exceeded the planned {sci options.cfl} at {summary.abovePlanned} FE inputs"
  let indices := List.range execution.components.length
  let amount (u : Array S) := indices.map fun i =>
    u.foldl (fun acc x => acc + (q * q) * (execution.coords x)[i]!) 0
  line "before" (amount initial)
  line "boundary" zero
  line "after" (amount state)
  IO.println s!"steps {steps} time {sci time}"
  if let some values := exact then
    let l1 := indices.map fun i =>
      (Array.zipWith (fun a b => (q * q) * Float.abs ((execution.coords a)[i]! - (execution.coords b)[i]!))
        state values).sum
    IO.println ("L1 errors = " ++ String.intercalate " " (l1.map sci))
  if dump then
    for u in state do line "cell" (execution.coords u)
  return 0

private def periodicRun {n : Nat} (c : CaseFile.Planar.Case) (r : CaseFile.Planar.Resolved n)
    (caseJson : Json) (dump : Bool) (output : Option RunOutput.Options) (args : List String)
    (nativeTrace : Option NativeCapture.Request)
    (f6 : Option (Contracts.LongHorizon.CaseSettings × Contracts.LongHorizon.Command)) : IO UInt32 := do
  let q := CaseFile.Planar.spacing n
  let mode := match c.scheme with
    | .muscl l => if l == "barth-jespersen" then PeriodicMUSCL.Mode.musclBJ else .musclNone
    | _ => .first
  let directional := match c.scheme with
    | .muscl name => if name == "none" || name == "barth-jespersen" then none else limiterOfName? name
    | _ => none
  let scalar (physics : FV1DDriver.Physics Float) (model flux : String) (params : List (String × Json))
      (claims : List String) : IO UInt32 :=
    let audit := match c.model, directional with
      | .burgers, some .vanLeer => burgersVanLeerBranches n
      | _, _ => fun _ => .ok .null
    runPeriodicModel f6 c r ⟨physics, q, CaseFile.Planar.Sampled.scalar?, (fun x => [x]), ["u"],
      model, flux, params, claims⟩ caseJson dump output args none nativeTrace audit
  if let some domain := c.invariantDomain then
    let params := match c.scheme with
      | .weno epsilon => [("weno_epsilon", RunOutput.number epsilon)]
      | _ => []
    match domain, c.model with
    | .burgersCheck lo hi, .burgers | .burgersScale lo hi, .burgers =>
      let model := Periodic2D.burgersModel (α := Float)
      let policy := HighOrderNative.interval lo hi (domain.mode == "scale")
      let physics := periodicInvariantPhysics r c.scheme model (scalarComponents Float)
        Periodic2D.burgersTransfer model.speed policy
      return ← runPeriodicModel f6 c r ⟨physics, 1, CaseFile.Planar.Sampled.scalar?, (fun x => [x]), ["u"],
        "burgers", "rusanov", params, domain.claims⟩ caseJson dump output args
    | .eulerCheck, .euler gamma =>
      let model := eulerCellModel gamma
      let policy : HighOrderNative.Policy CaseFile.Planar.EulerCell :=
        { finite := fun u => u.toArray.all Float.isFinite, valid := CaseFile.Planar.eulerAdmissible gamma }
      let physics := periodicInvariantPhysics r c.scheme model ⟨4, Vector.ofFn, Vector.get⟩
        (rusanov model (1 / 2)) (fun a l r => model.speed a l r / 2) policy
      return ← runPeriodicModel f6 c r ⟨physics, 1, CaseFile.Planar.Sampled.euler?, CaseFile.Planar.eulerCoordinates,
        CaseFile.Planar.eulerComponents, "euler", "rusanov", ("gamma", RunOutput.number gamma) :: params,
        domain.claims⟩ caseJson dump output args
    | _, _ =>
      IO.eprintln "fv2d: $.scheme.invariant_domain: selected mode does not match the model"
      return 1
  if c.flux == some .hll then
    return ← runPeriodicModel f6 c r ⟨FV2Driver.periodicHLLPhysics r c.shear, 1,
      CaseFile.Planar.Sampled.scalar?, (fun x => [x]), ["u"], "burgers", "hll", [],
      FV1DDriver.burgersHLLClaims⟩ caseJson dump output args
  if let .weno epsilon := c.scheme then
    let params := [("weno_epsilon", RunOutput.number epsilon)]
    match c.model with
    | .burgers =>
      let ⟨physics, prepare⟩ := FV2Driver.burgersWenoPhysics r epsilon
      return ← runPeriodicModel f6 c r ⟨physics, 1, CaseFile.Planar.Sampled.scalar?, (fun x => [x]), ["u"],
        "burgers", "rusanov", params, []⟩ caseJson dump output args (some prepare) nativeTrace
        (burgersWenoBranches r epsilon)
    | .euler gamma =>
      let ⟨physics, prepare⟩ := FV2Driver.eulerWenoPhysics r gamma epsilon
      return ← runPeriodicModel f6 c r ⟨physics, 1, CaseFile.Planar.Sampled.euler?, CaseFile.Planar.eulerCoordinates,
        CaseFile.Planar.eulerComponents, "euler", "rusanov", ("gamma", RunOutput.number gamma) :: params, []⟩
        caseJson dump output args (some prepare) nativeTrace (eulerCartesianBranchReport r .weno gamma epsilon)
    | .advection _ =>
      IO.eprintln "fv2d: $.scheme.reconstruction: WENO is available for Burgers and Euler in 2D"
      return 1
  match c.model with
  | .advection velocity =>
    let speed := Periodic2D.advectionLogicalSpeed c.shear velocity
    if !speed.isFinite then
      IO.eprintln "fv2d: $.model.velocity: non-finite logical speed for this shear"
      return 1
    let params := [("velocity", Json.arr #[RunOutput.number velocity.1, RunOutput.number velocity.2])]
    let spatial := match c.scheme with | .muscl _ => ["MD-MUSCL-X-I"] | _ => []
    let claims := spatial ++ ["MD-MUSCL-X-E"] ++ if c.time.integrator == "fe" then [] else ["MD-MUSCL-X-S"]
    scalar (FV2Driver.physics mode r c.shear velocity speed) "advection" "upwind" params claims
  | .burgers =>
    if let some limiter := directional then
      return ← scalar (FV2Driver.directionalBurgersPhysics limiter r q) "burgers" "rusanov" [] []
    let claims := ["MD-BURGERS-2D-C", "MD-BURGERS-2D-K", "MD-BURGERS-2D-R", "MD-BURGERS-2D-E"] ++
      if c.time.integrator == "fe" then [] else ["MD-BURGERS-2D-S"]
    scalar (FV2Driver.burgersPhysics mode r c.shear q) "burgers" "rusanov" [] claims
  | .euler gamma =>
    let topology := Periodic2D.generatedTopology n Nat.toFloat c.shear
    let reconstruction := match c.scheme with
      | .muscl _ => some (match directional with
        | some limiter => Reconstruction2D.directional r.grid.mesh topology limiter
        | none => Reconstruction2D.reconstruct r.grid.mesh topology r.seam mode 1)
      | _ => none
    let physics := eulerPhysics r.grid.mesh topology gamma (fun _ => Vector.ofFn Fin.elim0)
      reconstruction (Reconstruction2D.stencilCells r.seam)
    -- Euler's face-rate reduction already divides by cell area.
    runPeriodicModel f6 c r ⟨physics, 1, CaseFile.Planar.Sampled.euler?, CaseFile.Planar.eulerCoordinates,
      CaseFile.Planar.eulerComponents, "euler", "rusanov", [("gamma", RunOutput.number gamma)], []⟩
      caseJson dump output args none nativeTrace
      (eulerCartesianBranchReport r (if directional == some .vanLeer then .vanLeer else .firstOrder) gamma 0)

private def md64Eligible (c : CaseFile.Planar.Case) (n : Nat) : Bool :=
  let modelOk := match c.model with
    | .burgers | .euler _ => true
    | .advection _ => false
  let schemeOk := match c.scheme with
    | .firstOrder => true
    | .muscl name => name == "vanleer"
    | .weno _ => 5 ≤ n
  let targetOk := match c.time.stop with
    | .finalTime t => 0 < t
    | .steps _ => false
  modelOk && schemeOk && targetOk && c.time.integrator == "ssprk3" && c.shear == 0 &&
    c.invariantDomain.isNone && c.flux != some .hll

private def caseMain (args : List String) (output : Option RunOutput.Options) (snapshot budgetRequested : Bool)
    (nativeTrace : Option NativeCapture.Request)
    (f6Command : Option Contracts.LongHorizon.Command) (f7Verify : Option System.FilePath) : IO UInt32 := do
  let bad (msg : String) : IO UInt32 := do IO.eprintln s!"fv2d: {msg}"; return 1
  let (path, cells, dump) ← match parseCaseArgs args none none false with
    | .ok parsed => pure parsed
    | .error msg => return ← bad msg
  let bytes ← try IO.FS.readBinFile path catch e => return ← bad s!"cannot read {path}: {e}"
  let some text := String.fromUTF8? bytes | return ← bad s!"{path} is not valid UTF-8"
  let f9 := F9Driver.selected text
  if f9 || F8Driver.selected text then
    if cells.isSome || dump || budgetRequested || snapshot || nativeTrace.isSome ||
        f6Command.isSome || f7Verify.isSome then
      return ← if f9 then F9Driver.fail "incompatible-options" else F8Driver.fail "incompatible-options"
    return ← if f9 then F9Driver.generate 2 bytes output else F8Driver.generate 2 bytes output
  match F7Driver.selection text with
  | .error reason => return ← F7Driver.fail reason
  | .ok (some selected) =>
    if f6Command.isSome || nativeTrace.isSome || budgetRequested || dump ||
        (f7Verify.isSome && output.isSome) then
      return ← F7Driver.fail "unsupported-speed-policy-route"
    return ← try F7Driver.planarCase selected bytes cells output f7Verify
      catch e => F7Driver.fail (toString e)
  | .ok none =>
    if f7Verify.isSome then return ← F7Driver.fail "unsupported-speed-policy-route"
  let (f6, caseText) ← match f6Command with
    | none => pure (none, text)
    | some command =>
      if cells.isSome || output.isSome || dump || budgetRequested || nativeTrace.isSome then
        return ← Contracts.LongHorizon.rejectNative "incompatible-options"
      match (Json.parse text).bind Contracts.LongHorizon.decodeCaseSettings with
      | .error msg => return ← Contracts.LongHorizon.rejectNative msg
      | .ok (settings, legacy) =>
        if settings.shockBenchmark then
          return ← Contracts.LongHorizon.rejectNative "pde-benchmark-scope"
        else pure (some (settings, command), legacy.compress)
  let (header, version) ← match CaseFile.Planar.caseHeader caseText with
    | .ok header => pure header
    | .error msg => return ← bad msg
  if version != 2 then return ← bad "$.schema_version: fv2d requires schema version 2"
  if CaseFile.Indexed.selected header then
    if f6.isSome then return ← Contracts.LongHorizon.rejectNative "unsupported-route"
    if nativeTrace.isSome then return ← bad "md64: unsupported-route"
    if budgetRequested then return ← bad "2D cases do not support certification budgets"
    if cells.isSome then return ← bad "$.mesh.cells: --cells is only available for periodic-2d"
    let c ← match CaseFile.Indexed.decode2 header with
      | .ok c => pure c
      | .error msg => return ← bad msg
    let output := output.map fun o =>
      { o with every := if snapshot then o.every else c.snapshotEvery.getD o.every }
    return ← try indexedRun c dump output args catch e => bad (toString e)
  let c ← match CaseFile.Planar.decode2 header with
    | .ok c => pure c
    | .error msg => return ← bad msg
  if budgetRequested && c.invariantDomain.isNone then
    return ← bad "2D cases do not support certification budgets"
  let n := cells.getD c.cells
  if nativeTrace.isSome && !md64Eligible c n then return ← bad "md64: unsupported-route"
  if f6.isSome then
    let supportedModel := match c.model with | .burgers | .euler _ => true | _ => false
    let supportedScheme := match c.scheme with
      | .firstOrder => true
      | .muscl name => name == "vanleer"
      | .weno _ => 5 ≤ n
    unless supportedModel && supportedScheme && 2 ≤ n && n ≤ 8 && c.shear == 0 &&
        c.invariantDomain.isNone && c.flux != some .hll do
      return ← Contracts.LongHorizon.rejectNative "unsupported-route"
  if h : 2 ≤ n then
    let r ← match CaseFile.Planar.resolve c h with
      | .ok r => pure r
      | .error msg => return ← bad msg
    let snapshotOverride := if snapshot then output.map (·.every) else none
    let output := output.map fun o =>
      { o with every := snapshotOverride.or c.snapshotEvery |>.getD o.every }
    let resolved := Json.mkObj ([
      ("cells", toJson n), ("grading", toJson "periodic-2d"), ("shear", RunOutput.number c.shear),
      ("initial_sampling", CaseFile.Planar.samplingJson c.initial.sampling),
      ("exact_sampling", c.exact.elim Json.null (fun e => CaseFile.Planar.samplingJson e.sampling)),
      ("initial_state_word_order", toJson "component-major: every cell of the first component, then the next")]
      ++ CaseFile.Planar.geometryHashes r)
    let caseJson := Json.mkObj [
      ("schema_version", toJson (2 : Nat)), ("path", toJson path), ("sha256", toJson (CaseFile.Sha256.hash bytes)),
      ("content", (Json.parse text).toOption.getD Json.null),
      ("overrides", Json.mkObj [("cells", toJson cells), ("snapshot_every", toJson snapshotOverride)]),
      ("resolved", resolved)]
    periodicRun c r caseJson dump output args nativeTrace f6
  else
    bad "$.mesh.cells: must be an integer >= 2"

private def optionValue (flag : String) : List String → Option String
  | [] => none
  | arg :: rest =>
    if arg == flag then rest.head?
    else if arg.startsWith (flag ++ "=") then some ((arg.drop (flag.length + 1)).toString)
    else optionValue flag rest

private def hasInvariantDomainSelection (args : List String) : IO Bool := do
  let some path := optionValue "--case" args | return false
  try
    let text ← IO.FS.readFile path
    let .ok (header, 2) := CaseFile.Planar.caseHeader text | return false
    if CaseFile.Indexed.selected header then return false
    let some scheme := header.get? "scheme" | return false
    return (scheme.getObjVal? "invariant_domain").isOk
  catch _ => return false

def main (args : List String) : IO UInt32 := do
  if args.contains "--f9-spatial" then
    return ← F9Driver.spatialCommand args
  if args.contains "--f9-verify" then
    return ← F9Driver.command 2 args
  if args.contains "--f8-face-check" || args.contains "--f8-verify" then
    return ← F8Driver.command 2 args
  if let ["--f7-face-check", path] := args then
    return ← CFDLean.Exec.FV.Contracts.EulerFace.runFaceControl 2 ⟨path⟩
  if args.contains "--f7-face-check" then return ← F7Driver.fail "invalid-f7-face-check-option"
  let (args, f7Verify) ← match F7Driver.splitVerify args with
    | .ok result => pure result
    | .error reason => return ← F7Driver.fail reason
  let (args, f6) ← match Contracts.LongHorizon.parseCommand args with
    | .ok parsed => pure parsed
    | .error msg => return ← Contracts.LongHorizon.rejectNative msg
  let (args, nativeTrace) ← match NativeCapture.parseOption args with
    | .ok parsed => pure parsed
    | .error msg =>
      IO.eprintln s!"fv2d: {msg}"
      return 1
  let original := args
  let caseRun := args.contains "--case" || args.contains "--cells"
  if let some msg := retiredArgument args then
    IO.eprintln s!"fv2d: {msg}"
    return 1
  let model := optionValue "--model" args
  let mesh := optionValue "--mesh" args
  if model.isSome || mesh.isSome || args.contains "--model" || args.contains "--mesh" then
    let flag := if model.isSome || args.contains "--model" then "--model" else "--mesh"
    let m := model.getD "scalar"
    let g := mesh.getD "triangles"
    if ["scalar", "euler"].contains m && ["triangles", "patch"].contains g then
      IO.eprintln s!"fv2d: {flag} was retired; use --case cases/fixed-{m}-{g}.json (docs/guides/case-files.md)"
    else
      IO.eprintln s!"fv2d: {flag} was retired; see the fixed-mesh cases (docs/guides/case-files.md)"
    return 1
  let budgetRequested := args.any (fun arg =>
    ["--e1-", "--e1s-", "--e1i-", "--e1e-"].any (fun start => arg.startsWith start))
  let enableInterval ← if caseRun && budgetRequested then hasInvariantDomainSelection args else pure false
  if caseRun && budgetRequested && !enableInterval then
    IO.eprintln "fv2d: 2D cases do not support certification budgets"
    return 1
  let (args, output) ← match RunOutput.parse args (enableInterval := enableInterval) with
    | .ok result => pure result
    | .error e =>
      IO.eprintln s!"fv2d: {e}"
      return if caseRun then 1 else 2
  if caseRun then return ← caseMain args output (original.contains "--snapshot-every") budgetRequested nativeTrace f6 f7Verify
  if f7Verify.isSome then return ← F7Driver.fail "case-required"
  if f6.isSome then return ← Contracts.LongHorizon.rejectNative "case-required"
  if nativeTrace.isSome then
    IO.eprintln "fv2d: MD64 recording requires --case"
    return 1
  if args == ["--help"] then
    IO.println usage
    return 0
  IO.eprintln usage
  return 2
