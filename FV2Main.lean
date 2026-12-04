import RunOutput
import CFDLean.Exec.Euler2D
import CFDLean.Exec.FixedMeshFixtures
import CFDLean.Exec.PeriodicMUSCL
import CaseFile.Planar
import FV1DUnifiedDriver

open CFDLean.Exec.Mesh2D Lean

local instance : Zero (Euler.State Float) := ⟨fun _ => 0⟩
local instance : Add (Euler.State Float) := ⟨fun x y k => x k + y k⟩
local instance : Sub (Euler.State Float) := ⟨fun x y k => x k - y k⟩

private def line (label : String) (xs : List Float) : IO Unit :=
  IO.println (String.intercalate " " (label :: xs.map toString))

private def fixtureCells (fixture : String) (volumes : Array Float) : Array RunOutput.Cell :=
  let polygons : Array (List (Float × Float)) :=
    if fixture == "triangles" then #[[(0,0),(2,0),(2,1)], [(0,0),(2,1),(0,2)]]
    else #[[(0,0),(1,0),(1,1),(0,1)], [(1,0),(2,0),(2,1),(1,1)],
      [(0,1),(1,1),(1,2),(0,2)], [(1,1),(2,1),(2,2),(1,2)]]
  Array.zipWith (fun w vs =>
    let n := vs.length.toFloat
    { x := (vs.map Prod.fst).sum / n, y := (vs.map Prod.snd).sum / n,
      measure := w, vertices := vs }) volumes polygons

private def report2d {n ni nb : Nat} {S : Type} [Zero S] [Add S] [Sub S]
    (m : Mesh Float n ni nb) (scale : Float → S → S) (flux : Area Float → S → S → S)
    (coords : S → List Float) (u : Values S n) (ext : Values S nb) (dump : Bool)
    (output : Option RunOutput.Options) (model fixture : String) (args : List String)
    (parameters : List (String × Json)) (components : List String) : IO Unit := do
  let dt := 0.125
  let (fs,bs) := transfers m flux u ext
  let next := advance m scale dt u (scatter m fs bs)
  let amount := fun (state : Values S n) =>
    Fin.foldl n (fun acc i => acc + scale m.volume[i] state[i]) 0
  line "before" (coords (amount u))
  line "boundary" (coords (bs.toArray.foldl (· + ·) 0))
  line "after" (coords (amount next))
  if let some options := output then
    let initial := u.toArray.map coords
    let writer ← RunOutput.start options (fixtureCells fixture m.volume.toArray) components initial [
      ("executable", toJson "fv2d"), ("model", toJson model), ("arguments", toJson args),
      ("flux", toJson (if model == "euler" then "rusanov" else "upwind")),
      ("reconstruction", toJson "first-order"), ("limiter", .null),
      ("time_integrator", toJson "forward-euler"), ("cfl_limit", .null),
      ("timestep_policy", toJson "fixed-benchmark-step"), ("parameters", Json.mkObj parameters),
      ("mesh", Json.mkObj [("dimension", toJson (2 : Nat)), ("cells", toJson n),
        ("kind", toJson fixture), ("boundary", toJson (if model == "euler" then "copy-owner" else "prescribed"))])]
    writer.sample 0 0 0 initial none none
    writer.sample 1 dt dt (next.toArray.map coords) none none true (coords (bs.toArray.foldl (· + ·) 0))
    writer.finish 1 dt
  if dump then
    for q in fs.toArray do line "face" (coords q)
    for q in next.toArray do line "cell" (coords q)

private def run (model fixture : String) (dump : Bool) (output : Option RunOutput.Options) (args : List String) : IO UInt32 := do
  let x : Fixtures.Fixture Float := if fixture == "triangles" then Fixtures.triangles else Fixtures.patch
  let some m := decode? (fun v => v.isFinite && v > 0) x.volumes x.faces x.boundaries
    | throw (IO.userError "invalid built-in geometry")
  if model == "scalar" then
    let some u := field? x.means x.volumes.size | throw (IO.userError "invalid scalar field")
    let some ext := field? x.exterior x.boundaries.size | throw (IO.userError "invalid exterior field")
    report2d m (· * ·) (upwind x.velocity) (fun a => [a]) u ext dump output model fixture args
      [("velocity", Json.arr #[RunOutput.number x.velocity.1, RunOutput.number x.velocity.2])] ["u"]
  else
    let u : Values (Euler.State Float) x.volumes.size := Vector.ofFn fun i =>
      if fixture == "triangles" && i.val == 1 then Euler.state 4 4 (-4) 14 else Euler.state 2 2 (-2) 7
    let ext := Vector.ofFn fun j : Fin x.boundaries.size => u[m.boundary[j].1]
    report2d m (fun a s k => a * s k) (Euler.flux 2 Float.abs Float.sqrt max)
      (fun s => [s 0,s 1,s 2,s 3]) u ext dump output model fixture args
      [("gamma", toJson (2 : Nat))] ["density","x_momentum_density","y_momentum_density","total_energy_density"]
  return 0

private def usage : String :=
  "usage: fv2d --case FILE [--cells N] [--snapshot-every K] [--dump] [--output DIR]\n\
   fixtures: fv2d --model scalar|euler [--mesh triangles|patch] [--dump]"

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
  | "--model" :: _, _, _, _ => .error (retiredMessage "--model" "model.name")
  | arg :: _, _, _, _ => .error s!"unexpected case argument '{arg}'"

def FV2Driver.physics {n : Nat} (mode : PeriodicMUSCL.Mode) (r : CaseFile.Planar.Resolved n)
    (velocity : Area Float) (speed : Float) (integrator : CFDLean.Exec.FV1D.TimeIntegrator) :
    FV1DDriver.Physics Float :=
  let mesh := r.grid.mesh
  let field (u : Array Float) : Values Float (n * n) :=
    Vector.ofFn fun i => u[i.val]!
  let fe := PeriodicMUSCL.forwardEuler mode 1 mesh r.seam velocity
  let step := match integrator with
    | .forwardEuler => fe
    | .ssprk2 => PeriodicMUSCL.ssprk2 mode 1 mesh r.seam velocity
    | .ssprk3 => PeriodicMUSCL.ssprk3 mode 1 mesh r.seam velocity
  ⟨Float.isFinite, "non-finite periodic state", fun _ => .ok (speed, 0),
    fun dt u => (fe dt (field u)).toArray,
    fun a u b v => Array.zipWith (fun x y => a * x + b * y) u v,
    fun dt u => (step dt (field u)).toArray⟩

open FV1DDriver in
private def periodicRun {n : Nat} (c : CaseFile.Planar.Case) (r : CaseFile.Planar.Resolved n)
    (caseJson : Json) (dump : Bool) (output : Option RunOutput.Options) (args : List String) : IO UInt32 := do
  let fail (code : UInt32) (msg : String) : IO UInt32 := do
    IO.eprintln s!"fv2d: {msg}"
    return code
  let .advection velocity := c.model
  let q := CaseFile.Planar.spacing n
  let speed := Float.abs (velocity.1 - c.shear * velocity.2) + Float.abs velocity.2
  if !speed.isFinite then return ← fail 1 "$.model.velocity: non-finite logical speed for this shear"
  let (mode, spatial, limiter) := match c.scheme with
    | .muscl l => (if l == "barth-jespersen" then PeriodicMUSCL.Mode.musclBJ else .musclNone,
        "muscl", toJson l)
    | _ => (.first, "first-order", Json.null)
  let integrator : CFDLean.Exec.FV1D.TimeIntegrator := match c.time.integrator with
    | "fe" => .forwardEuler
    | "ssprk2" => .ssprk2
    | _ => .ssprk3
  let schedule : Schedule := match c.time.stop, c.time.policy with
    | .steps k, _ => .fixedSteps k
    | .finalTime t, "adaptive" => .adaptive t
    | .finalTime t, _ => .fixedTime t
  let options : NumericalOptions := ⟨c.time.cfl, c.time.cflMax, integrator, schedule⟩
  let physics := FV2Driver.physics mode r velocity speed integrator
  let plan ← match planRun options q physics r.initial with
    | .ok plan => pure plan
    | .error msg => return ← fail 2 (msg.replace "--final-time" "time.final_time")
  let plannedFinal := match schedule, plan.dt with
    | .fixedSteps k, some dt => k.toFloat * dt
    | .fixedSteps _, none => 0
    | .fixedTime t, _ | .adaptive t, _ => t
  let exact ← match CaseFile.Planar.reference c r (some plannedFinal) with
    | .ok values => pure values
    | .error msg => return ← fail 1 s!"{msg} (at the planned final time {sci plannedFinal})"
  let rows := Array.map (fun u : Float => [u])
  let cells := r.grid.centers.toArray.mapIdx fun i (x, y) =>
    ({ x, y, measure := q * q, vertices := r.vertices[i]! } : RunOutput.Cell)
  let writer ← output.mapM fun opts => do
    let ids := (if spatial == "muscl" then ["MD-MUSCL-X-I"] else []) ++ ["MD-MUSCL-X-E"] ++
      (if c.time.integrator == "fe" then [] else ["MD-MUSCL-X-S"])
    let out ← RunOutput.start opts cells ["u"] (rows r.initial) [
      ("executable", toJson "fv2d"), ("model", toJson "advection"), ("arguments", toJson args),
      ("flux", toJson "upwind"), ("reconstruction", toJson spatial), ("limiter", limiter),
      ("time_integrator", toJson (integratorName integrator)), ("cfl_limit", RunOutput.number options.cfl),
      ("timestep_policy", toJson schedule.name), ("case", caseJson), ("exact_real_refinement", toJson ids),
      ("parameters", Json.mkObj [("velocity", Json.arr #[RunOutput.number velocity.1, RunOutput.number velocity.2]),
        ("cfl", RunOutput.number options.cfl), ("cfl_max", RunOutput.number options.cflMax),
        ("final_time", schedule.target.elim Json.null RunOutput.number), ("steps_planned", toJson plan.count)]),
      ("mesh", Json.mkObj [("dimension", toJson (2 : Nat)), ("kind", toJson "periodic-2d"),
        ("boundary", toJson "periodic"), ("cells", toJson (n * n)), ("n", toJson n),
        ("shear", RunOutput.number c.shear), ("edge_scale", RunOutput.number (Float.sqrt r.grid.scaleSquared))])]
    out.sample 0 0 0 (rows r.initial) (some options.cfl) none false [0]
    out.diagnostics.flush
    pure out
  let (steps, time, state, summary) ← match ← evolve physics options plan q r.initial (fun saved => do
      if let some out := writer then
        out.sample saved.number saved.time saved.dt (rows saved.output) (some options.cfl) (some saved.cfl)
          saved.final [0]
        out.diagnostics.flush) with
    | .ok result => pure result
    | .error msg => return ← fail 2 msg
  if let some out := writer then
    let info := Json.mkObj [("max_stage_cfl", RunOutput.number summary.maximum),
      ("stage_cfl_above_planned", toJson summary.abovePlanned)]
    { out with metadata := out.metadata ++ [("run_summary", info)] }.finish steps time (exact.map rows)
  if summary.abovePlanned > 0 then
    IO.eprintln s!"fv2d: warning: stage CFL exceeded the planned {sci options.cfl} at {summary.abovePlanned} FE inputs"
  let amount := fun (u : Array Float) => u.foldl (fun acc x => acc + (q * q) * x) 0
  line "before" [amount r.initial]
  line "boundary" [0]
  line "after" [amount state]
  IO.println s!"steps {steps} time {sci time}"
  if let some values := exact then
    let l1 := (Array.zipWith (fun a b => (q * q) * Float.abs (a - b)) state values).sum
    IO.println s!"L1 errors = {sci l1}"
  if dump then
    for u in state do line "cell" [u]
  return 0

private def caseMain (args : List String) (output : Option RunOutput.Options) (snapshot : Bool) : IO UInt32 := do
  let bad (msg : String) : IO UInt32 := do IO.eprintln s!"fv2d: {msg}"; return 1
  let (path, cells, dump) ← match parseCaseArgs args none none false with
    | .ok parsed => pure parsed
    | .error msg => return ← bad msg
  let bytes ← try IO.FS.readBinFile path catch e => return ← bad s!"cannot read {path}: {e}"
  let some text := String.fromUTF8? bytes | return ← bad s!"{path} is not valid UTF-8"
  let c ← match CaseFile.Planar.decode text with
    | .ok c => pure c
    | .error msg => return ← bad msg
  let n := cells.getD c.cells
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
    periodicRun c r caseJson dump output args
  else
    bad "$.mesh.cells: must be an integer >= 2"

def main (args : List String) : IO UInt32 := do
  let original := args
  let caseRun := args.contains "--case" || args.contains "--cells"
  if let some msg := retiredArgument args then
    IO.eprintln s!"fv2d: {msg}"
    return 1
  let certOptions := ["--e1-budget", "--e1s-budget", "--e1i-budget", "--e1i-width"]
  if caseRun && args.any (fun arg => certOptions.contains ((arg.splitOn "=").headD arg)) then
    IO.eprintln "fv2d: periodic 2D cases do not support certification budgets"
    return 1
  let (args, output) ← match RunOutput.parse args with
    | .ok result => pure result
    | .error e =>
      IO.eprintln s!"fv2d: {e}"
      return if caseRun then 1 else 2
  if caseRun then return ← caseMain args output (original.contains "--snapshot-every")
  let dump := args.getLast? == some "--dump"
  match (if dump then args.dropLast else args) with
  | ["--help"] =>
    IO.println usage
    return 0
  | ["--model", model] | ["--model", model, "--mesh", "triangles"] =>
    if model == "scalar" || model == "euler" then return ← run model "triangles" dump output args
  | ["--model", model, "--mesh", "patch"] =>
    if model == "scalar" || model == "euler" then return ← run model "patch" dump output args
  | _ => pure ()
  IO.eprintln usage
  return 2
