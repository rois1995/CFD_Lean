import CaseFile.Indexed

/-!
`caseCheck FILE [--cells N] [--time T]` loads a case file, resolves it and prints one compact JSON object. Binary64
values are printed as decimal strings of their unsigned 64-bit words. Exit code 1 means invalid input. This executable
exists for tests and debugging; it is trusted driver code outside the proofs. `caseCheck --sha256 FILE` prints only the
SHA-256 of the file bytes, for tests of the hash.
-/
open Lean CaseFile

private def usage : String := "usage: caseCheck FILE [--cells N] [--time T]\n   or: caseCheck --sha256 FILE"

private def parseArgs : List String → Option String → Option Nat → Option Float →
    Except String (String × Option Nat × Option Float)
  | [], some f, n, t => .ok (f, n, t)
  | [], none, _, _ => .error usage
  | "--cells" :: v :: rest, f, none, t => match v.toNat? with
    | some (n+1) => if n + 1 > maxCells then .error s!"--cells must be at most {maxCells}"
        else parseArgs rest f (some (n+1)) t
    | _ => .error "--cells needs an integer >= 1"
  | "--time" :: v :: rest, f, n, none => match Expr.parse (.constants #[]) v with
    | .ok e =>
      let x := Expr.eval {} e
      if x.isFinite && x ≥ 0 then parseArgs rest f n (some x) else .error "--time needs a finite value >= 0"
    | .error e => .error s!"--time: {e.render}"
  | a :: rest, none, n, t => if a.startsWith "--" then .error usage else parseArgs rest (some a) n t
  | _ :: _, some _, _, _ => .error usage

def main (args : List String) : IO UInt32 := do
  let fail (msg : String) : IO UInt32 := do IO.eprintln s!"caseCheck: {msg}"; return 1
  if let ["--sha256", file] := args then
    let bytes ← try IO.FS.readBinFile file catch e => return ← fail s!"cannot read {file}: {e}"
    IO.println (Sha256.hash bytes)
    return 0
  match parseArgs args none none none with
  | .error e => fail e
  | .ok (file, cells, time) =>
    let bytes ← try IO.FS.readBinFile file catch e => return ← fail s!"cannot read {file}: {e}"
    let some text := String.fromUTF8? bytes | fail s!"{file} is not valid UTF-8"
    let report : D Json := do
      let (o, version) ← Planar.caseHeader text
      match version with
      | 1 => return (← resolve (← decode text) cells time).toJson
      | 2 =>
        if Indexed.selected o then
          if cells.isSome then throw "$.mesh.cells: --cells is only available for periodic-2d"
          if time.isSome then throw "--time is only available for cases with an exact solution"
          return Indexed.report (← Indexed.decode2 o)
        let c ← Planar.decode2 o
        let n := cells.getD c.cells
        if h : 2 ≤ n then Planar.report c (← Planar.resolve c h) time
        else throw "$.mesh.cells: must be an integer >= 2"
      | _ => throw s!"$.schema_version: unsupported schema version {version}; this reader supports 1 and 2"
    match report with
    | .error e => fail e
    | .ok r =>
      let out := match r with
        | .obj m => Json.obj (m.insert "sha256" (toJson (Sha256.hash bytes)))
        | j => j
      IO.println out.compress
      return 0
