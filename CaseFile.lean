import CaseFile.Float64
import CaseFile.Sha256
import CaseFile.Expr
import CaseFile.Schema
import CaseFile.Mesh
import CaseFile.Sample

/-!
# User-defined case files

Trusted driver code outside the proofs, like the `Float.sin` initialization of `fv1d`. A case file
(`docs/guides/case-files.md`) describes a 1D case on the periodic unit interval. This library decodes it, resolves the
mesh and samples the initial condition and the optional exact solution. It produces binary64 inputs (widths, initial
state, reference state) and nothing else.

The E1 and E1S certificates start from the initial state words and exclude initialization, so they do not depend on this
library. The library imports only Lean core (`Lean.Data.Json`) and no `CFDLean` module.
-/
namespace CaseFile
open Lean

/-- A case with its mesh and sampled states. -/
structure Resolved where
  case : Case
  mesh : Mesh
  initial : Array (Array Float)
  /-- The exact-solution time and state, when the case has an exact solution and a time was given. -/
  exact : Option (Float × Array (Array Float))

/-- Resolve a decoded case. `cells` overrides `mesh.cells`. `time` is required when the case has an exact solution. -/
def resolve (c : Case) (cells : Option Nat := none) (time : Option Float := none) : Except String Resolved := do
  let n := cells.getD c.cells
  if n == 0 then throw "cells must be at least 1"
  if n > maxCells then throw s!"cells must be at most {maxCells}"
  let budget (path : String) (s : Sampling) : Except String Unit :=
    if n * s.pointsPerCell > maxPoints then
      throw s!"{path}: cells × points per cell = {n * s.pointsPerCell} exceeds {maxPoints}"
    else pure ()
  budget "$.initial_condition.sampling" c.initial.sampling
  if let some e := c.exact then budget "$.exact_solution.sampling" e.sampling
  let consts := c.constants.map (·.value)
  let mesh ← resolveMesh n consts c.grading
  let initial ← sample "$.initial_condition" c.model consts mesh c.initial 0
  let exact ← match c.exact, time with
    | none, _ => pure none
    | some _, none => throw "$.exact_solution: the case has an exact solution, so a time is required"
    | some e, some t => do
      if !(t.isFinite && t ≥ 0) then throw "time must be finite and nonnegative"
      pure (some (t, ← sample "$.exact_solution" c.model consts mesh e t))
  return ⟨{ c with cells := n }, mesh, initial, exact⟩

/-! ## JSON rendering, binary64 values as word strings -/

private def w (x : Float) : Json := toJson (word x)
private def ws (xs : Array Float) : Json := toJson (xs.map word)

def Sampling.toJson (s : Sampling) : Json :=
  let (values, rule) := describe s
  let (kind, extra) : String × List (String × Json) := match s with
    | .center => ("center", [])
    | .gauss n => ("gauss", [("points", Lean.toJson n)])
    | .composite m n => ("composite", [("subcells", Lean.toJson m), ("points", Lean.toJson n)])
  Json.mkObj ([("kind", Lean.toJson kind)] ++ extra ++ [("values", Lean.toJson values), ("rule", Lean.toJson rule)])

def Fields.toJson : Fields → Json
  | .burgers u => Json.mkObj [("u", Lean.toJson u.source)]
  | .euler r v p => Json.mkObj [("density", Lean.toJson r.source), ("velocity", Lean.toJson v.source),
      ("pressure", Lean.toJson p.source)]

def Resolved.toJson (r : Resolved) : Json :=
  let c := r.case
  let model := match c.model with
    | .burgers => Json.mkObj [("name", Lean.toJson "burgers")]
    | .euler g => Json.mkObj [("name", Lean.toJson "euler"), ("gamma_word", w g)]
    | .advection v => Json.mkObj [("name", Lean.toJson "advection"), ("velocity_word", w v)]
  let grading := match c.grading with
    | .uniform => Json.mkObj [("kind", Lean.toJson "uniform")]
    | .geometric q => Json.mkObj [("kind", Lean.toJson "geometric"), ("ratio_word", w q)]
    | .widths _ => Json.mkObj [("kind", Lean.toJson "widths")]
    | .map f => Json.mkObj [("kind", Lean.toJson "map"), ("expression", Lean.toJson f.source)]
  let scheme := match c.scheme with
    | .firstOrder => [("reconstruction", Lean.toJson "first-order")]
    | .muscl l => [("reconstruction", Lean.toJson "muscl"), ("limiter", Lean.toJson l)]
    | .weno e => [("reconstruction", Lean.toJson "weno-js5"), ("weno_epsilon_word", w e)]
  let scheme := Json.mkObj (scheme ++ (c.flux.toList.map fun flux => ("flux", Lean.toJson flux.name)))
  let stop := match c.time.stop with
    | .finalTime t => ("final_time_word", w t)
    | .steps n => ("steps", Lean.toJson n)
  let comps := Lean.toJson (components c.model)
  let exact := match c.exact, r.exact with
    | some e, some (t, s) => Json.mkObj [("sampling", e.sampling.toJson), ("fields", e.fields.toJson),
        ("time_word", w t), ("components", comps), ("state", Lean.toJson (s.map (·.map word)))]
    | _, _ => Json.null
  Json.mkObj [
    ("schema_version", Lean.toJson (1 : Nat)),
    ("description", Lean.toJson c.description),
    ("model", model),
    ("constants", Lean.toJson (c.constants.map fun k =>
      Json.mkObj [("name", Lean.toJson k.name), ("value", Lean.toJson k.source), ("value_word", w k.value)])),
    ("mesh", Json.mkObj [("cells", Lean.toJson c.cells), ("grading", grading), ("domain", Lean.toJson "[0, 1] periodic"),
      ("seam_ratio_word", w r.mesh.seamRatio)]),
    ("widths", ws r.mesh.widths),
    ("centers", ws r.mesh.centers),
    ("initial_condition", Json.mkObj [("sampling", c.initial.sampling.toJson), ("fields", c.initial.fields.toJson),
      ("components", comps), ("state", Lean.toJson (r.initial.map (·.map word)))]),
    ("exact_solution", exact),
    ("scheme", scheme),
    ("time", Json.mkObj [("integrator", Lean.toJson c.time.integrator), ("cfl_word", w c.time.cfl),
      ("cfl_max_word", w c.time.cflMax),
      ("policy", Lean.toJson c.time.policy), stop]),
    ("output", Json.mkObj [("snapshot_every", Lean.toJson c.snapshotEvery)])]

end CaseFile
