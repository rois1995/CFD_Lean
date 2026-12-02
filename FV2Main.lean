import RunOutput
import CFDLean.Exec.Euler2D
import CFDLean.Exec.FixedMeshFixtures
import CFDLean.Exec.PeriodicMUSCL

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

private inductive PeriodicTime where
  | fe | ssprk2 | ssprk3
  deriving BEq

private structure PeriodicOptions where
  n : Nat
  shear : Float
  mode : PeriodicMUSCL.Mode
  integrator : PeriodicTime
  finalTime : Float
  cfl : Float

private def periodicFlags : List String → List (String × String) →
    Except String (List (String × String))
  | [], seen => .ok seen
  | key :: value :: rest, seen =>
    if !(["--n", "--shear", "--recon", "--limiter", "--time", "--final-time", "--cfl"].contains key) then
      .error s!"unknown periodic option {key}"
    else if (seen.lookup key).isSome then .error s!"specify {key} only once"
    else periodicFlags rest ((key, value) :: seen)
  | [key], _ => .error s!"missing value for {key}"

private def finiteDecimal (text : String) : Option Float := do
  let value ← if text.startsWith "-" then
    (parseFloat? (text.drop 1).toString).map Neg.neg
    else parseFloat? text
  if value.isFinite then some value else none

private def parsePeriodic (fixture : String) (args : List String) : Except String PeriodicOptions := do
  let flags ← periodicFlags args []
  let some n := (flags.lookup "--n").bind String.toNat? | throw "--n requires an integer >= 2"
  if n < 2 then throw "--n requires an integer >= 2"
  let shear ← if fixture == "sheared" then do
    let some shear := (flags.lookup "--shear").bind finiteDecimal
      | throw "--mesh sheared requires a finite --shear"
    pure shear
  else if (flags.lookup "--shear").isSome then throw "--shear requires --mesh sheared" else pure 0
  let mode ← match (flags.lookup "--recon").getD "first", (flags.lookup "--limiter").getD "none" with
    | "first", "none" => pure PeriodicMUSCL.Mode.first
    | "muscl", "none" => pure .musclNone
    | "muscl", "bj" => pure .musclBJ
    | _, _ => throw "--recon first|muscl and --limiter none|bj, with bj requiring muscl"
  let integrator ← match (flags.lookup "--time").getD "fe" with
    | "fe" => pure PeriodicTime.fe
    | "ssprk2" => pure .ssprk2
    | "ssprk3" => pure .ssprk3
    | _ => throw "--time requires fe, ssprk2 or ssprk3"
  let some finalTime := finiteDecimal ((flags.lookup "--final-time").getD "0.5")
    | throw "--final-time requires a positive finite number"
  if finalTime ≤ 0 then throw "--final-time requires a positive finite number"
  let some cfl := finiteDecimal ((flags.lookup "--cfl").getD "0.25")
    | throw "--cfl requires a finite number in (0, 1]"
  if cfl ≤ 0 || cfl > 1 then throw "--cfl requires a finite number in (0, 1]"
  return ⟨n, shear, mode, integrator, finalTime, cfl⟩

private def finitePoint (p : Area Float) : Bool := p.1.isFinite && p.2.isFinite

private def periodicRun (fixture : String) (o : PeriodicOptions) (dump : Bool)
    (output : Option RunOutput.Options) (args : List String) : IO Unit := do
  let n := o.n
  if h : 2 ≤ n then
    let grid := Periodic.generate h Nat.toFloat o.shear
    let mesh := grid.mesh
    let seam := Periodic.generateSeam h Nat.toFloat o.shear
    let q := (1 : Float) / n.toFloat
    let speedX := 1 + o.shear
    let speed := Float.abs speedX + 1
    let cap := o.cfl * q / speed
    if !cap.isFinite || cap ≤ 0 then throw (IO.userError "invalid periodic timestep")
    let corner := fun i j : Nat => (i.toFloat * q + o.shear * (j.toFloat * q), j.toFloat * q)
    let cells := Array.ofFn fun i : Fin (n * n) =>
      let (row, column) := (CFDLean.PeriodicMesh2D.cellIndex n).symm i
      let ix := column.val
      let iy := row.val
      let (x, y) := grid.centers[i]
      ({ x, y, measure := mesh.volume[i], vertices :=
        [corner ix iy, corner (ix + 1) iy, corner (ix + 1) (iy + 1), corner ix (iy + 1)] } : RunOutput.Cell)
    if !grid.scaleSquared.isFinite || grid.scaleSquared ≤ 0 ||
        grid.midpoints.toArray.any (! finitePoint ·) ||
        mesh.interior.toArray.any (fun face => !finitePoint face.area) ||
        seam.displacements.toArray.any (fun p => !(finitePoint p.1 && finitePoint p.2)) ||
        seam.offsets.toArray.any (fun p => !(finitePoint p.1 && finitePoint p.2)) ||
        cells.any (fun c => !c.x.isFinite || !c.y.isFinite || !c.measure.isFinite || c.measure ≤ 0 ||
          c.vertices.any (! finitePoint ·)) then
      throw (IO.userError "invalid periodic geometry")
    let pi : Float := 3.141592653589793
    let sinc := Float.sin (pi * q) / (pi * q)
    let mean := fun t => Vector.ofFn fun i : Fin (n * n) =>
      let (row, column) := (CFDLean.PeriodicMesh2D.cellIndex n).symm i
      let xi := (column.val.toFloat + 0.5) * q
      let eta := (row.val.toFloat + 0.5) * q
      1 + sinc * Float.sin (2 * pi * (xi - speedX * t)) +
        (sinc / 2) * Float.cos (2 * pi * (eta + t))
    let initial := mean 0
    let reference := mean o.finalTime
    let finite := fun (state : Values Float (n * n)) => state.toArray.all Float.isFinite
    if !(finite initial && finite reference) then throw (IO.userError "non-finite periodic reference")
    let velocity : Area Float := (1, -1)
    let advance := match o.integrator with
      | .fe => PeriodicMUSCL.forwardEuler o.mode 1 mesh seam velocity
      | .ssprk2 => PeriodicMUSCL.ssprk2 o.mode 1 mesh seam velocity
      | .ssprk3 => PeriodicMUSCL.ssprk3 o.mode 1 mesh seam velocity
    let rows := fun (state : Values Float (n * n)) => state.toArray.map fun u => [u]
    let amount := fun (state : Values Float (n * n)) =>
      Fin.foldl (n * n) (fun acc i => acc + mesh.volume[i] * state[i]) 0
    let writer ← output.mapM fun opts => do
      let recon := match o.mode with | .first => "first-order" | _ => "muscl"
      let limiter := match o.mode with | .musclBJ => toJson "bj" | _ => Json.null
      let timeName := match o.integrator with | .fe => "forward-euler" | .ssprk2 => "ssprk2" | .ssprk3 => "ssprk3"
      let out ← RunOutput.start opts cells ["u"] (rows initial) [
        ("executable", toJson "fv2d"), ("model", toJson "scalar"), ("arguments", toJson args),
        ("flux", toJson "upwind"), ("reconstruction", toJson recon), ("limiter", limiter),
        ("time_integrator", toJson timeName), ("cfl_limit", RunOutput.number o.cfl),
        ("timestep_policy", toJson "periodic-advection-clipped"),
        ("parameters", Json.mkObj [("benchmark", toJson "periodic-sine-cosine"),
          ("velocity", Json.arr #[toJson (1 : Int), toJson (-1 : Int)])]),
        ("mesh", Json.mkObj [("dimension", toJson (2 : Nat)), ("kind", toJson fixture),
          ("boundary", toJson "periodic"), ("cells", toJson (n * n)), ("n", toJson n),
          ("shear", RunOutput.number o.shear), ("edge_scale", RunOutput.number (Float.sqrt grid.scaleSquared))])]
      out.sample 0 0 0 (rows initial) (some o.cfl) none false [0]
      pure out
    let mut time := (0 : Float)
    let mut steps := (0 : Nat)
    let mut state := initial
    while time < o.finalTime do
      let remaining := o.finalTime - time
      let dt := min remaining cap
      let nextTime := if dt == remaining then o.finalTime else time + dt
      if !dt.isFinite || dt ≤ 0 || !nextTime.isFinite || nextTime ≤ time then
        throw (IO.userError "periodic timestep does not advance time")
      state := advance dt state
      if !finite state then throw (IO.userError "non-finite periodic state")
      steps := steps + 1
      time := nextTime
      if let some out := writer then
        out.sample steps time dt (rows state) (some o.cfl) (some (dt * speed / q)) (time == o.finalTime) [0]
    if let some out := writer then out.finish steps time (some (rows reference))
    line "before" [amount initial]
    line "boundary" [0]
    line "after" [amount state]
    IO.println s!"steps {steps} time {sci time}"
    if dump then
      for u in state.toArray do line "cell" [u]
  else
    throw (IO.userError "--n requires an integer >= 2")


def main (args : List String) : IO UInt32 := do
  let usage := "fv2d --model scalar|euler [--mesh triangles|patch] [--dump]"
  let original := args
  let (args, output) ← match RunOutput.parse args with
    | .ok result => pure result
    | .error e =>
      IO.eprintln s!"fv2d: {e}"
      return 2
  let dump := args.getLast? == some "--dump"
  match (if dump then args.dropLast else args) with
  | ["--help"] =>
    IO.println usage
    IO.println "fv2d --model scalar --mesh cartesian|sheared --n N [--shear S] [--recon first|muscl] [--limiter none|bj] [--time fe|ssprk2|ssprk3] [--final-time T] [--cfl C] [--dump]"
    return 0
  | ["--model", model] | ["--model", model, "--mesh", "triangles"] =>
    if model == "scalar" || model == "euler" then return ← run model "triangles" dump output args
  | ["--model", model, "--mesh", "patch"] =>
    if model == "scalar" || model == "euler" then return ← run model "patch" dump output args
  | "--model" :: "scalar" :: "--mesh" :: fixture :: rest =>
    if fixture == "cartesian" || fixture == "sheared" then
      match parsePeriodic fixture rest with
      | .error e => IO.eprintln s!"fv2d: {e}"; return 2
      | .ok options =>
        try
          if output.any (fun o => o.e1Budget.isSome || o.e1sBudget.isSome) then
            throw (IO.userError "unsupported certification budget for periodic fv2d")
          periodicRun fixture options dump output original
          return 0
        catch e =>
          IO.eprintln s!"fv2d: {e}"
          return 2
  | _ => pure ()
  IO.eprintln usage
  return 2
