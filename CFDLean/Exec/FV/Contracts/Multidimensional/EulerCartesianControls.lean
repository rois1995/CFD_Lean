import CFDLean.Exec.FV.Contracts.Multidimensional.EulerCartesianChecker
import CaseFile.Planar

/-! Independent refusal cases for raw WENO choices, used-state margins and stage rates. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open Lean CFDLean.Exec.E1.Interval
open Mesh2D (Values)

def checkEulerCartesianControls : Except String Json := do
  let nativeMean : CaseFile.Planar.EulerCell := #v[1.0, 0.0, 0.0, 1.0]
  let nativeZero : CaseFile.Planar.EulerCell := #v[0.0, 0.0, 0.0, 1.0]
  let native : Values CaseFile.Planar.EulerCell 3 := #v[nativeMean, nativeZero, nativeMean]
  let used := CartesianWeno.selectSide (CaseFile.Planar.eulerAdmissible 2) native nativeMean
  unless used.toArray == #[nativeMean, nativeMean, nativeMean] do throw "native-side-fallback"
  let p := 160
  let gamma := constant p 2
  let zero := constant p 0
  let one := constant p 1
  let mean : CartesianEuler.State (Eval p) := #v[one, zero, zero, one]
  let mixed : Eval p := ⟨round p (-(1 / 2^25)) (1 / 2^25)⟩
  let mixedPoint : CartesianEuler.State (Eval p) := #v[mixed, zero, zero, one]
  let shadow := #[mean, mixedPoint, mean]
  match auditEulerCartesianChoices gamma shadow with
  | .error .ambiguousAdmissibility => pure ()
  | _ => throw "ambiguous-admissibility control was accepted"
  let positiveLow : Eval p := ⟨round p (1 / 2^25) (1 / 2^23)⟩
  let positivePoint : CartesianEuler.State (Eval p) := #v[positiveLow, zero, zero, one]
  match auditEulerCartesianChoices gamma #[mean, positivePoint, mean], auditEulerCartesianMargins gamma positivePoint with
  | .ok true, .error .densityMargin => pure ()
  | _, _ => throw "density-margin control was accepted"
  let stationary : CartesianEuler.State (Eval p) := #v[one, zero, zero, constant p (1/2)]
  match intervalEulerCartesianForward (n := 2) (by decide) .firstOrder gamma zero (constant p (1/2))
      (Vector.replicate 4 stationary) with
  | .error .cfl => pure ()
  | _ => throw "stage-rate CFL control was accepted"
  return Json.mkObj [
    ("native_raw_density_zero", toJson "whole-side-fallback"),
    ("interval_raw_density_mixed_sign", toJson "ambiguous-admissibility"),
    ("positive_density_interval_crosses_margin", toJson "density-margin"),
    ("held_stage_three_uniform_rate", toJson "cfl")]

end CFDLean.Exec.FV.Contracts.Multidimensional
