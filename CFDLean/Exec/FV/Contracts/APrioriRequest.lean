import CFDLean.Exec.FV.Contracts.APrioriRun
import Lean.Data.Json.Parser


namespace FP2RequestLex

open Lean Std.Internal.Parsec Std.Internal.Parsec.String

inductive Reserved where
  | probe
  | fields (values : Std.TreeMap.Raw String String)
  | invalid

private def position : Parser Nat := fun it => .success it it.2.offset.byteIdx

private def quoted : Parser String := do
  skipChar '"'
  Json.Parser.str

private partial def skipDigits : Parser Unit := do
  unless ← isEof do
    let c ← peek!
    if '0' ≤ c && c ≤ '9' then
      skip
      skipDigits

/-- Validate number syntax without allocating a numeric value. -/
private def skipNumber : Parser Unit := do
  let _ ← optional (pchar '-')
  (skipChar '0' <|> (do
    Json.Parser.lookahead (fun c => '1' ≤ c ∧ c ≤ '9') "1-9"
    skipDigits))
  if (← optional (pchar '.')).isSome then
    let _ ← digit
    skipDigits
  if (← optional (pchar 'e' <|> pchar 'E')).isSome then
    let _ ← optional (pchar '-' <|> pchar '+')
    let _ ← digit
    skipDigits

private partial def members {σ : Type} (visit : σ → String → Parser σ) (acc : σ) : Parser σ := do
  let key ← quoted
  ws
  skipChar ':'
  ws
  let acc ← visit acc key
  ws
  match ← any with
  | '}' => pure acc
  | ',' => ws *> members visit acc
  | _ => fail "expected ',' or '}'"

private def object {σ : Type} (visit : σ → String → Parser σ) (empty : σ) : Parser σ := do
  skipChar '{'
  ws
  if (← peek!) == '}' then skip *> pure empty else members visit empty

private inductive Container where
  | array
  | object (keys : Std.TreeMap.Raw String Unit)

private def objectKey (keys : Std.TreeMap.Raw String Unit) : Parser (Std.TreeMap.Raw String Unit) := do
  let key ← quoted
  if keys.contains key then fail s!"duplicate object key {key.quote}"
  ws
  skipChar ':'
  ws
  return keys.insert key ()

/-- Keep the JSON nesting stack in data, including each object's duplicate-key state. -/
private partial def scanValue (stack : Array Container) (valueExpected : Bool) : Parser Unit := do
  if valueExpected then
    match ← peek! with
    | '{' =>
      skip
      ws
      if (← peek!) == '}' then
        skip
        scanValue stack false
      else
        let keys ← objectKey ∅
        scanValue (stack.push (.object keys)) true
    | '[' =>
      skip
      ws
      if (← peek!) == ']' then
        skip
        scanValue stack false
      else
        scanValue (stack.push .array) true
    | c =>
      match c with
      | '"' => let _ ← quoted
      | 't' => skipString "true"
      | 'f' => skipString "false"
      | 'n' => skipString "null"
      | _ => skipNumber
      scanValue stack false
  else
    let some parent := stack.back? | return ()
    ws
    match ← any, parent with
    | ']', .array | '}', .object _ => scanValue stack.pop false
    | ',', .array => ws *> scanValue stack true
    | ',', .object keys =>
      ws
      let keys ← objectKey keys
      scanValue (stack.pop.push (.object keys)) true
    | _, .array => fail "expected ',' or ']'"
    | _, .object _ => fail "expected ',' or '}'"

private def skipCheckedValue : Parser Unit := scanValue #[] true

private def fieldNames : List String := ["amplitude_word", "timestep_cap_word", "max_steps", "error_budget"]

def reserved : Parser Reserved := do
  if (← peek!) != '{' then
    skipCheckedValue
    return .invalid
  let (keys, strings) ← object (fun (state : Std.TreeMap.Raw String Unit × Std.TreeMap.Raw String String) key => do
    if state.1.contains key then fail s!"duplicate object key {key.quote}"
    let keys := state.1.insert key ()
    if (← peek!) == '"' then return (keys, state.2.insert key (← quoted))
    skipCheckedValue
    return (keys, state.2)) (∅, ∅)
  if keys.isEmpty then return .probe
  if keys.size != fieldNames.length || !fieldNames.all strings.contains then return .invalid
  return .fields strings

private partial def skipQuotedRest : Parser Unit := do
  match ← any with
  | '"' => pure ()
  | '\\' => skip *> skipQuotedRest
  | _ => skipQuotedRest

private partial def skipNested (depth : Nat) : Parser Unit := do
  if depth == 0 then return ()
  match ← any with
  | '{' | '[' => skipNested (depth + 1)
  | '}' | ']' => skipNested (depth - 1)
  | '"' => skipQuotedRest *> skipNested depth
  | _ => skipNested depth

private def skipOpaque : Parser Unit := do
  match ← peek! with
  | '{' | '[' => skip *> skipNested 1
  | '"' => skip *> skipQuotedRest
  | _ => skipCheckedValue

structure Selected where
  start : Nat
  stop : Nat
  value : Reserved

private def methodObject : Parser (Nat × Option Selected) :=
  object (fun (acc : Nat × Option Selected) key => do
    if key != "a-priori" then
      skipOpaque
      return acc
    let start ← position
    let value ← reserved
    let stop ← position
    return (acc.1+1, some ⟨start, stop, value⟩)) (0, none)

/-- Find the reserved member while leaving every unrelated JSON value to the pinned parser. -/
def select : Parser (Option Selected) := do
  ws
  if (← peek!) != '{' then return none
  let (methods, count, found) ← object (fun (acc : Nat × Nat × Option Selected) key => do
    if key != "methods" then
      skipOpaque
      return acc
    if (← peek!) != '{' then
      skipOpaque
      return (acc.1+1, acc.2.1, acc.2.2)
    let (n, entry) ← methodObject
    return (acc.1+1, acc.2.1+n, entry <|> acc.2.2)) (0, 0, none)
  if count > 0 && (methods != 1 || count != 1) then
    fail "duplicate methods or a-priori key"
  return found

def sanitized (bytes : ByteArray) (entry : Selected) : ByteArray :=
  bytes.extract 0 entry.start ++ "{}".toUTF8 ++ bytes.extract entry.stop bytes.size

private def deferred (s : String) : Bool :=
  match Parser.run select s with
  | .ok (some ⟨_, _, .invalid⟩) => true
  | _ => false

private def invalidFile (s : String) : Bool := (Parser.run select s).isOk == false

#guard deferred "{\"methods\":{\"a-priori\":1e999999999}}"
#guard deferred "{\"methods\":{\"a-priori\":[{\"deep\":1e999999999}]}}"
#guard invalidFile "{\"methods\":{\"a-priori\":[1,]}}"
#guard invalidFile "{\"methods\":{\"a-priori\":01}}"
#guard invalidFile "{\"methods\":{\"a-priori\":{}},\"methods\":{}}"
#guard invalidFile "{\"methods\":{\"a-priori\":{},\"a-prior\\u0069\":{}}}"
#guard !invalidFile "{\"methods\":{},\"methods\":{}}"

end FP2RequestLex

namespace FP2RequestStream

open Lean

private structure Cursor where
  bytes : ByteArray := .empty
  index : Nat := 0
  spool : Option IO.FS.Handle := none

private abbrev Scan := StateT Cursor IO

private def peek (h : IO.FS.Handle) : Scan (Option UInt8) := do
  let c ← get
  if let some byte := c.bytes[c.index]? then return some byte
  let bytes ← h.read 65536
  if let some spool := c.spool then spool.write bytes
  set { c with bytes, index := 0 }
  return bytes[0]?

private def consume (h : IO.FS.Handle) : Scan (Option UInt8) := do
  let byte ← peek h
  if byte.isSome then modify fun c => { c with index := c.index + 1 }
  return byte

private def space (b : UInt8) : Bool := b == 0x20 || b == 9 || b == 10 || b == 13

private partial def nextNonspace (h : IO.FS.Handle) : Scan (Option UInt8) := do
  let byte ← peek h
  if byte.any space then
    let _ ← consume h
    nextNonspace h
  else
    pure byte

private partial def scanString (h : IO.FS.Handle) (limit : Nat) (raw : ByteArray) (escaped : Bool) :
    Scan (Option ByteArray) := do
  match ← consume h with
  | none => return none
  | some byte =>
    let raw := if raw.size < limit then raw.push byte else raw
    if byte == 0x22 && !escaped then
      return if raw.size < limit then some raw else none
    scanString h limit raw (byte == 0x5c && !escaped)

private def keyMatches (h : IO.FS.Handle) (key : String) : Scan Bool := do
  let some 0x22 ← consume h | return false
  let raw ← scanString h (6 * key.utf8ByteSize + 3) (.mk #[0x22]) false
  return ((raw.bind String.fromUTF8?).bind fun s => (Json.parse s).toOption) == some (.str key)

private partial def skipContainer (h : IO.FS.Handle) (depth : Nat) : Scan Unit := do
  if depth == 0 then return
  match ← consume h with
  | none => return
  | some 0x22 =>
    let _ ← scanString h 0 .empty false
    skipContainer h depth
  | some 0x5b | some 0x7b => skipContainer h (depth + 1)
  | some 0x5d | some 0x7d => skipContainer h (depth - 1)
  | _ => skipContainer h depth

private partial def skipAtom (h : IO.FS.Handle) : Scan Unit := do
  let stop := fun b => space b || b == 0x2c || b == 0x5d || b == 0x7d
  let byte ← peek h
  if byte.any (fun b => !stop b) then
    let _ ← consume h
    skipAtom h

private def skipValue (h : IO.FS.Handle) : Scan Unit := do
  match ← nextNonspace h with
  | some 0x22 =>
    let _ ← consume h
    let _ ← scanString h 0 .empty false
  | some 0x5b | some 0x7b =>
    let _ ← consume h
    skipContainer h 1
  | _ => skipAtom h

/-- Only framing is needed to classify an oversized input. The regular reader
validates UTF-8 and JSON after enforcing the applicable byte cap. -/
private partial def scanMembers (h : IO.FS.Handle) (wanted : String) (found : Scan Bool) : Scan Bool := do
  let some 0x22 ← nextNonspace h | return false
  let keyMatch ← keyMatches h wanted
  let some 0x3a ← nextNonspace h | return false
  let _ ← consume h
  if keyMatch then
    if ← found then return true
  else
    skipValue h
  let some 0x2c ← nextNonspace h | return false
  let _ ← consume h
  scanMembers h wanted found

private def probeOrSubstantive (h : IO.FS.Handle) : Scan Bool := do
  match ← nextNonspace h with
  | none => return false
  | some 0x7b =>
    let _ ← consume h
    if (← nextNonspace h) == some 0x7d then
      let _ ← consume h
      return false
    return true
  | some _ => return true

private def scanMethods (h : IO.FS.Handle) : Scan Bool := do
  if (← nextNonspace h) == some 0x7b then
    let _ ← consume h
    if ← scanMembers h "a-priori" (probeOrSubstantive h) then return true
    if (← nextNonspace h) == some 0x7d then
      let _ ← consume h
    return false
  skipValue h
  return false

private def substantive (h : IO.FS.Handle) (start : Cursor := {}) : IO Bool := do
  let scanner : Scan Bool := do
    let some 0x7b ← nextNonspace h | return false
    let _ ← consume h
    scanMembers h "methods" (scanMethods h)
  scanner.run' start

private partial def readThrough (h : IO.FS.Handle) (cap : Nat) (bytes : ByteArray) : IO ByteArray := do
  if bytes.size > cap then return bytes
  let next ← h.read ((min 65536 (cap + 1 - bytes.size)).toUSize)
  if next.isEmpty then return bytes
  readThrough h cap (bytes ++ next)

private partial def copyRest (input spool : IO.FS.Handle) : IO Unit := do
  let bytes ← input.read 65536
  unless bytes.isEmpty do
    spool.write bytes
    copyRest input spool

/-- Count the prefix before accepting a substantive request. Oversized legacy streams
may require the entire input, including their first buffer. -/
def read (path : System.FilePath) (maxBytes := 128 * 1024 * 1024) : IO ByteArray := do
  let h ← IO.FS.Handle.mk path .read
  let within ← readThrough h maxBytes .empty
  if within.size ≤ maxBytes then return within
  let tooBig := IO.userError "a-priori guarantees request exceeds the byte limit"
  let regular ← try pure ((← path.metadata).type == .file) catch _ => pure false
  if regular then
    h.rewind
    if ← substantive h then throw tooBig
    h.rewind
    return ← h.readBinToEnd
  IO.FS.withTempFile fun spool saved => do
    spool.write within
    if ← substantive h {bytes := within, spool := some spool} then throw tooBig
    copyRest h spool
    spool.flush
    IO.FS.readBinFile saved

end FP2RequestStream


namespace FP2RequestValues
open CFDLean.Exec FV.Contracts.APriori

structure Raw where
  amplitude : String
  timestepCap : String
  steps : String
  budget : String

/-- Each component is counted before decimal conversion. Bad syntax in one
component cannot hide the resource excess of another component. -/
private def decimal (s : String.Slice) (maxDigits : Nat) : Except Failure Nat :=
  if s.utf8ByteSize > maxDigits then .error .resourceLimit
  else if s.isEmpty || !s.toString.all (fun c => '0' ≤ c && c ≤ '9') then .error .invalidParameters
  else (s.toString.toNat?).elim (.error .invalidParameters) Except.ok

private def limit (result : Except Failure Nat) (maxValue : Nat) : Except Failure Nat := do
  let value ← result
  if value > maxValue then throw .resourceLimit
  return value

private def components (s : String) : Except Failure (Nat × Nat) := do
  let split := s.toSlice.find '/'
  let numerator := decimal (s.toSlice.sliceTo split) 617
  let denominator :=
    if h : split = s.toSlice.endPos then .ok 1
    else decimal (s.toSlice.sliceFrom (split.next h)) 617
  let N := limit numerator (2^2048-1)
  let D := limit denominator (2^2048-1)
  if N == .error .resourceLimit || D == .error .resourceLimit then throw .resourceLimit
  return (← N, ← D)

private def validatedWord (n : Nat) : Except Failure Float := do
  if n ≥ 2^64 then throw .invalidParameters
  let w := Float.ofBits n.toUInt64
  let some q := CFDLean.Exec.E1.value w | throw .invalidParameters
  if q < 0 then throw .invalidParameters
  return w

def steps (raw : Raw) : Except Failure Nat := limit (decimal raw.steps.toSlice 20) 4096

def validate (raw : Raw) (K := steps raw) : Except Failure Request := do
  let A := decimal raw.amplitude.toSlice 20
  let T := decimal raw.timestepCap.toSlice 20
  let budget := components raw.budget
  if A == .error .resourceLimit || T == .error .resourceLimit ||
     K == .error .resourceLimit || budget == .error .resourceLimit then throw .resourceLimit
  let ⟨N, D⟩ ← budget
  let k ← K
  if k == 0 || D == 0 then throw .invalidParameters
  return ⟨← validatedWord (← A), ← validatedWord (← T), k, Rat.divInt N D⟩

private def check (raw : Raw) : Except Failure Unit := (validate raw).map (fun _ => ())
#guard check ⟨"9223372036854775808", "000", "0001", "001/2"⟩ = .ok ()
#guard check ⟨"-0", "0", "1", "1"⟩ = .error .invalidParameters
#guard check ⟨"0", "0", "0", "1"⟩ = .error .invalidParameters
#guard check ⟨"0", "0", "1", "1/0"⟩ = .error .invalidParameters
#guard check ⟨"0", "0", "1", "1/1/1"⟩ = .error .invalidParameters
#guard check ⟨"18446744073709551616", "0", "1", "1"⟩ = .error .invalidParameters
#guard check ⟨"-0", "0", "4097", "1"⟩ = .error .resourceLimit
#guard check ⟨"0", "0", "1", toString (2^2048 : Nat) ++ "/" ++ toString (2^2048 : Nat)⟩ =
  .error .resourceLimit
end FP2RequestValues

