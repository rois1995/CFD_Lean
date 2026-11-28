import CFDLean.Exec.Euler2D
import CFDLean.Exec.FixedMeshFixtures

open CFDLean.Exec.Mesh2D

local instance : Zero (Euler.State Float) := ⟨fun _ => 0⟩
local instance : Add (Euler.State Float) := ⟨fun x y k => x k + y k⟩
local instance : Sub (Euler.State Float) := ⟨fun x y k => x k - y k⟩

private def line (label : String) (xs : List Float) : IO Unit :=
  IO.println (String.intercalate " " (label :: xs.map toString))

private def report {n ni nb : Nat} {S : Type} [Zero S] [Add S] [Sub S]
    (m : Mesh Float n ni nb) (scale : Float → S → S) (flux : Area Float → S → S → S)
    (coords : S → List Float) (u : Values S n) (ext : Values S nb) (dump : Bool) : IO Unit := do
  let dt := 0.125
  let (fs,bs) := transfers m flux u ext
  let next := advance m scale dt u (scatter m fs bs)
  let amount := fun (state : Values S n) =>
    Fin.foldl n (fun acc i => acc + scale m.volume[i] state[i]) 0
  line "before" (coords (amount u))
  line "boundary" (coords (bs.toArray.foldl (· + ·) 0))
  line "after" (coords (amount next))
  if dump then
    for q in fs.toArray do line "face" (coords q)
    for q in next.toArray do line "cell" (coords q)

private def run (model fixture : String) (dump : Bool) : IO UInt32 := do
  let x : Fixtures.Fixture Float := if fixture == "triangles" then Fixtures.triangles else Fixtures.patch
  let some m := decode? (fun v => v.isFinite && v > 0) x.volumes x.faces x.boundaries
    | throw (IO.userError "invalid built-in geometry")
  if model == "scalar" then
    let some u := field? x.means x.volumes.size | throw (IO.userError "invalid scalar field")
    let some ext := field? x.exterior x.boundaries.size | throw (IO.userError "invalid exterior field")
    report m (· * ·) (upwind x.velocity) (fun a => [a]) u ext dump
  else
    let u : Values (Euler.State Float) x.volumes.size := Vector.ofFn fun i =>
      if fixture == "triangles" && i.val == 1 then Euler.state 4 4 (-4) 14 else Euler.state 2 2 (-2) 7
    let ext := Vector.ofFn fun j => u[m.boundary[j].1]
    report m (fun a s k => a * s k) (Euler.flux 2 Float.abs Float.sqrt max)
      (fun s => [s 0,s 1,s 2,s 3]) u ext dump
  return 0

def main (args : List String) : IO UInt32 := do
  let usage := "fv2d --model scalar|euler [--mesh triangles|patch] [--dump]"
  let dump := args.getLast? == some "--dump"
  match (if dump then args.dropLast else args) with
  | ["--help"] => IO.println usage; return 0
  | ["--model", model] | ["--model", model, "--mesh", "triangles"] =>
    if model == "scalar" || model == "euler" then return ← run model "triangles" dump
  | ["--model", model, "--mesh", "patch"] =>
    if model == "scalar" || model == "euler" then return ← run model "patch" dump
  | _ => pure ()
  IO.eprintln usage
  return 2
