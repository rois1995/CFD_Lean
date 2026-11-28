import RunOutput
import CFDLean.Exec.Euler2D
import CFDLean.Exec.FixedMeshFixtures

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

def main (args : List String) : IO UInt32 := do
  let usage := "fv2d --model scalar|euler [--mesh triangles|patch] [--dump]"
  let (args, output) ← match RunOutput.parse args with
    | .ok result => pure result
    | .error e =>
      IO.eprintln s!"fv2d: {e}"
      return 2
  let dump := args.getLast? == some "--dump"
  match (if dump then args.dropLast else args) with
  | ["--help"] => IO.println usage; return 0
  | ["--model", model] | ["--model", model, "--mesh", "triangles"] =>
    if model == "scalar" || model == "euler" then return ← run model "triangles" dump output args
  | ["--model", model, "--mesh", "patch"] =>
    if model == "scalar" || model == "euler" then return ← run model "patch" dump output args
  | _ => pure ()
  IO.eprintln usage
  return 2
