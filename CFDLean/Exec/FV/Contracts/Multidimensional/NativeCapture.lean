import CFDLean.Exec.FV.Contracts.Multidimensional.Stages
import FV1DUnifiedDriver
import CaseFile.Float64
import CaseFile.Sha256

/-! Ordered binary64 evidence from the ordinary native step callback. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional.NativeCapture

open Lean FV1DDriver

def parseOption (args : List String) : Except String (List String × Option System.FilePath) :=
  match args with
  | [] => .ok ([], none)
  | ["--md64-trace"] => .error "--md64-trace requires a file"
  | "--md64-trace" :: path :: rest => do
    let (others, previous) ← parseOption rest
    if path.isEmpty || path.startsWith "--" then throw "--md64-trace requires a file"
    if previous.isSome then throw "specify --md64-trace only once"
    return (others, some path)
  | arg :: rest => do
    let (others, path) ← parseOption rest
    return (arg :: others, path)

private def words {S : Type} (coords : S → List Float) (state : Array S) : Array (List String) :=
  state.map fun cell => (coords cell).map CaseFile.word

private def recordRow {S : Type} (physics : Physics S) (scale : Float) (coords : S → List Float)
    (branch : Array S → Except String Json) (saved : SavedStep S) : Except String Json := do
  let values := stages (physics.fe saved.dt) physics.blend saved.input
  let output := words coords saved.output
  unless words coords values[5] == output do throw "word-binding"
  let inputs : _root_.Vector (Fin 6) 3 := #v[0, 1, 3]
  let outputs : _root_.Vector Nat 3 := #v[1, 2, 4]
  let visits ← (List.finRange 3).mapM fun i => do
    let (speed, cell) ← (physics.radius values[inputs[i]]).mapError fun _ => "invalid-rate"
    let branches ← branch values[inputs[i]]
    return Json.mkObj [("spatial_branches", branches),
      ("visit", toJson (i.val + 1)), ("input_slot", toJson inputs[i].val), ("output_slot", toJson outputs[i]),
      ("rate_word", toJson (CaseFile.word speed)), ("rate_cell", toJson cell),
      ("native_cfl_word", toJson (CaseFile.word (saved.dt * speed / scale)))]
  return Json.mkObj [
    ("number", toJson saved.number), ("time_word", toJson (CaseFile.word saved.time)),
    ("dt_word", toJson (CaseFile.word saved.dt)), ("native_max_cfl_word", toJson (CaseFile.word saved.cfl)),
    ("final", toJson saved.final), ("input", toJson (words coords saved.input)), ("output", toJson output),
    ("slots", toJson (values.toArray.map (words coords))), ("fe_visits", toJson visits)]

structure Recorder (S : Type) where
  observe : SavedStep S → IO Unit
  finish : Nat → Float → Array S → IO Unit

/-- This records the actual accepted inputs and outputs, and refuses a pure-tableau mismatch. -/
def start {S : Type} (path : System.FilePath) (physics : Physics S) (scale : Float)
    (coords : S → List Float) (initial : Array S) (metadata : List (String × Json))
    (branch : Array S → Except String Json := fun _ => .ok .null) : IO (Recorder S) := do
  let captured ← IO.mkRef (#[] : Array (Except String Json))
  let observe (saved : SavedStep S) := captured.modify (·.push (recordRow physics scale coords branch saved))
  let finish (count : Nat) (time : Float) (state : Array S) := do
    let rows ← captured.get
    unless rows.size = count do throw (IO.userError "md64: unfinished-trace")
    let rows ← match rows.mapM id with
      | .error msg => throw (IO.userError s!"md64: {msg}")
      | .ok rows => pure rows
    let executable ← IO.FS.readBinFile "/proc/self/exe"
    let record := Json.mkObj (metadata ++ [
      ("schema_version", toJson (1 : Nat)), ("trace_kind", toJson "md64-native-saved-step"),
      ("word_format", toJson "unsigned-binary64-decimal"), ("component_layout", toJson "cell-major"),
      ("executable_sha256", toJson (CaseFile.Sha256.hash executable)),
      ("native_run_scale_word", toJson (CaseFile.word scale)),
      ("initial", toJson (words coords initial)), ("steps", toJson rows),
      ("count", toJson count), ("final_time_word", toJson (CaseFile.word time)),
      ("final", toJson (words coords state))])
    IO.FS.writeFile path (record.compress ++ "\n")
  return ⟨observe, finish⟩

end CFDLean.Exec.FV.Contracts.Multidimensional.NativeCapture
