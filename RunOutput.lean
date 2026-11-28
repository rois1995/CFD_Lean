import Driver
import Lean.Data.Json

/-! Versioned run files for native drivers. -/
namespace RunOutput
open Lean System

structure Options where
  directory : FilePath
  every : Nat

def parse (args : List String) : Except String (List String × Option Options) :=
  loop args [] none none
where
  loop : List String → List String → Option FilePath → Option Nat →
      Except String (List String × Option Options)
    | [], kept, some path, every => .ok (kept.reverse, some ⟨path, every.getD 1⟩)
    | [], kept, none, none => .ok (kept.reverse, none)
    | [], _, none, some _ => .error "--snapshot-every requires --output"
    | "--output" :: path :: rest, kept, none, every =>
      if path.isEmpty || path.startsWith "--" then .error "--output needs a directory"
      else loop rest kept (some ⟨path⟩) every
    | "--snapshot-every" :: count :: rest, kept, path, none =>
      match count.toNat? with
      | some (n+1) => loop rest kept path (some (n+1))
      | _ => .error "--snapshot-every needs a positive step count"
    | "--output" :: _, _, _, _ => .error "specify one --output directory"
    | "--snapshot-every" :: _, _, _, _ => .error "specify one --snapshot-every count"
    | arg :: rest, kept, path, every => loop rest (arg :: kept) path every

structure Cell where
  x : Float
  y : Float := 0
  measure : Float
  vertices : List (Float × Float) := []
  deriving Inhabited

structure Writer where
  options : Options
  cells : Array Cell
  components : List String
  initial : List Float
  diagnostics : IO.FS.Handle
  metadata : List (String × Json)

/-- Round the exact binary64 value to 17 significant decimal digits for round trips. -/
private def decimal (x : Float) : String :=
  if !x.isFinite || x == 0 then sci x else
  let bits := x.toBits.toNat
  let exponent := bits / 2^52 % 2048
  let mantissa := bits % 2^52 + if exponent == 0 then 0 else 2^52
  let shift : Int := Int.ofNat (max 1 exponent) - 1075
  let places := (-shift).toNat
  let digits := toString (mantissa * 2^shift.toNat * 5^places)
  let length := digits.length
  let drop := length - 17
  let rounded := if drop == 0 then digits else
    let head := (digits.take 17).toString.toNat!.succ
    if ((digits.drop 17).take 1).toString.toNat! >= 5 then toString head else (digits.take 17).toString
  let power : Int := Int.ofNat drop - Int.ofNat places
  s!"{if x < 0 then "-" else ""}{rounded}e{power}"

def number (x : Float) : Json :=
  (Json.parse (decimal x)).toOption.getD Json.null

def csv (columns : List String) : String := String.intercalate "," columns ++ "\n"

private def geometry (id : Nat) (cell : Cell) : List String :=
  [toString id, decimal cell.x, decimal cell.y, decimal cell.measure]

private def integrals (cells : Array Cell) (state : Array (List Float)) (count : Nat) : List Float :=
  (List.range count).map fun k => (Array.zipWith (fun c q => c.measure * q[k]!) cells state).sum

def start (options : Options) (cells : Array Cell) (components : List String)
    (state : Array (List Float)) (metadata : List (String × Json)) : IO Writer := do
  let path := options.directory
  IO.FS.createDirAll (path.parent.getD ⟨"."⟩)
  -- Claim the run directory before writing any files.
  IO.FS.createDir path
  IO.FS.createDir (path / "snapshots")
  let mesh ← IO.FS.Handle.mk (path / "mesh.csv") .write
  mesh.putStr (csv ["cell_id", "x", "y", "measure", "vertices"])
  for i in [:cells.size] do
    let c := cells[i]!
    let vertices := c.vertices.map (fun (x,y) => decimal x ++ " " ++ decimal y)
    mesh.putStr (csv (geometry i c ++ [String.intercalate "|" vertices]))
  let diagnostics ← IO.FS.Handle.mk (path / "diagnostics.csv") .write
  diagnostics.putStr (csv (["step","time","dt","cfl_limit","cfl_used"] ++
    (["integral_", "drift_", "min_", "max_", "boundary_rate_"].flatMap fun p =>
      components.map (p ++ ·))))
  return ⟨options, cells, components, integrals cells state components.length, diagnostics, metadata⟩

private def writeState (writer : Writer) (path : FilePath) (step : Nat) (time : Float)
    (state : Array (List Float)) : IO Unit := do
  let file ← IO.FS.Handle.mk path .write
  file.putStr (csv (["step","time","cell_id","x","y","measure"] ++ writer.components))
  for i in [:writer.cells.size] do
    file.putStr (csv ([toString step, decimal time] ++ geometry i writer.cells[i]! ++ state[i]!.map decimal))

def Writer.sample (writer : Writer) (step : Nat) (time dt : Float) (state : Array (List Float))
    (cflLimit cflUsed : Option Float) (final : Bool := false) (rates : List Float := []) : IO Unit := do
  if !time.isFinite || !dt.isFinite || state.any (fun row => row.any (! ·.isFinite)) then
    throw (IO.userError "non-finite state in structured output")
  let totals := integrals writer.cells state writer.components.length
  let extrema := (List.range writer.components.length).map fun k => state.map (·[k]!)
  let drift := List.zipWith (· - ·) totals writer.initial
  let boundary := if rates.isEmpty then writer.components.map (fun _ => "") else rates.map decimal
  writer.diagnostics.putStr (csv ([toString step, decimal time, decimal dt,
    cflLimit.elim "" decimal, cflUsed.elim "" decimal] ++
    (totals ++ drift ++ extrema.map CFDLean.Exec.minArray ++ extrema.map CFDLean.Exec.maxArray).map decimal ++ boundary))
  if step % writer.options.every == 0 || final then
    let digits := toString step
    let name := "solution_" ++ String.ofList (List.replicate (6 - digits.length) '0') ++ digits ++ ".csv"
    writeState writer (writer.options.directory / "snapshots" / name) step time state

def Writer.finish (writer : Writer) (steps : Nat) (time : Float)
    (reference : Option (Array (List Float)) := none) : IO Unit := do
  if let some state := reference then
    writeState writer (writer.options.directory / "reference.csv") steps time state
  writer.diagnostics.flush
  let revision ← IO.getEnv "CFDLEAN_REVISION"
  let manifest := Json.mkObj (writer.metadata ++ [
    ("format_version", toJson (1 : Nat)), ("revision", toJson revision),
    ("arithmetic_backend", toJson "Float/binary64"), ("initial_time", toJson (0 : Nat)),
    ("final_time", number time), ("steps", toJson steps), ("snapshot_every", toJson writer.options.every),
    ("components", toJson writer.components), ("reference", if reference.isSome then toJson "reference.csv" else .null)])
  -- The manifest is the completion marker.
  IO.FS.writeFile (writer.options.directory / "run.json") (manifest.pretty ++ "\n")

end RunOutput
