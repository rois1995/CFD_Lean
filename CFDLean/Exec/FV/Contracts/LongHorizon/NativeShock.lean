import CFDLean.Exec.FV.Contracts.LongHorizon.NativeOptions

/-! Digest-bound comparison data for the exact moving Euler shock benchmark. -/

namespace CFDLean.Exec.FV.Contracts.LongHorizon

open Lean

def shockMetadata (c : CaseFile.Case) (mesh : CaseFile.Mesh) : Except String Json := do
  let invalid := "pde-benchmark-scope"
  let .euler gamma := c.model | throw invalid
  let .firstOrder := c.scheme | throw invalid
  let .uniform := c.grading | throw invalid
  let .center := c.initial.sampling | throw invalid
  let .euler density velocity pressure := c.initial.fields | throw invalid
  unless c.cells == 64 && mesh.widths.size == 64 && mesh.centers.size == 64 &&
      gamma.toBits == (1.4 : Float).toBits && c.time.cfl == 0.25 && c.time.cflMax == 0.5 &&
      c.time.policy == "fixed" && c.flux != some .hll &&
      c.invariantDomain.isNone && c.exact.isNone &&
      density.source == "if x < 1/2 then 1 else 8/3" &&
      velocity.source == "if x < 1/2 then 3 else 7/4" &&
      pressure.source == "if x < 1/2 then 5/7 else 45/14" do
    throw invalid
  -- Reconstruct the native uniform mesh faces from its observed widths.
  let faces := mesh.widths.foldl (fun (nodes : Array Float) w => nodes.push (nodes.back! + w)) #[0]
  for i in [:mesh.widths.size] do
    unless E1.value faces[i]! == some ((i : ℚ) / 64) &&
        E1.value (faces[i]! + mesh.widths[i]! / 2) == E1.value mesh.centers[i]! do
      throw invalid
  unless E1.value faces.back! == some 1 do throw invalid
  let firstFace := 30
  let lastFace := 34
  let reach := 3 * 8
  unless reach ≤ firstFace && lastFace - 1 + reach < mesh.widths.size do throw invalid
  return Json.mkObj [
    ("schema_version", toJson (1 : Nat)), ("reference_id", toJson shockBenchmarkId),
    ("source_sha256", toJson "ec7abcd64c2322ce854db17e6bb69c8d2fe0977afe234f07555fd23469c4f19f"),
    ("unit_face_words", toJson (faces.map CaseFile.word)),
    ("physical_coordinate_scale", toJson "32"), ("physical_coordinate_offset", toJson "-16"),
    ("physical_time_scale", toJson "32"), ("physical_time_offset", toJson "0"),
    ("window_face_indices", toJson [firstFace, lastFace]),
    ("window_physical_faces", toJson ["-1", "1"]),
    ("provisional_dependency_cells", toJson [firstFace - reach, lastFace - 1 + reach]),
    ("native_exterior", Json.mkObj [
      ("rule", toJson "periodic-wrap"), ("paired_faces", toJson [0, mesh.widths.size]),
      ("prescribed_exterior_states", .null)]),
    ("reference_exterior", Json.mkObj [
      ("rule", toJson "constant-plateaus-of-unbounded-profile"),
      ("component_order", toJson ["density", "momentum", "energy"]),
      ("left_state", toJson ["1", "3", "44/7"]),
      ("right_state", toJson ["8/3", "14/3", "509/42"])]),
    ("reference_gamma", toJson "7/5"), ("reference_shock_speed", toJson "1"),
    ("reference_initial_shock_position", toJson "0"),
    ("pde_error_status", toJson "not_computed"), ("boundary_validity", toJson "pending")]

/-- Report the exact physical clock associated with the verified case metadata. -/
def addShockSummary (enabled : Bool) (unitTime : ℚ) (report : Json) : Json :=
  if enabled then
    let report := report.setObjVal! "physical_exact_time" (toJson (toString (32 * unitTime)))
    let report := report.setObjVal! "pde_error_status" (toJson "not_computed")
    report.setObjVal! "boundary_validity" (toJson "pending")
  else report

end CFDLean.Exec.FV.Contracts.LongHorizon
