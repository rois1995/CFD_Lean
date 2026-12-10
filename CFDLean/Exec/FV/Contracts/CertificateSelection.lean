import FV1DUnifiedDriver
import CFDLean.Exec.E1.SharedIntervalLimiter
import CFDLean.Exec.E1.EulerIntervalTrajectory
import CFDLean.Exec.E1.ShadowBurgers

/-! Structural certification coverage of the periodic binary64 fv1d dispatch. -/

namespace CFDLean.Exec.FV.Contracts.Certification

open FV1D

/-- The resolved choices used by fv1d. The case model carries gamma or velocity.
The periodic boundary and the model's numerical flux are fixed by this driver. -/
structure Path where
  model : CaseFile.Model
  reconstruction : ReconstructionOption Float
  time : TimeIntegrator
  mesh : MeshOption Float

inductive Family where
  | burgersDyadic | musclDyadic | eulerDyadic | burgersShadow
  deriving DecidableEq, Repr

/-- A witness keeps the actual numerical parameters. Success of the associated
checker on particular words is a separate premise. -/
inductive Witness : Path → Type where
  | burgers (dx : Float) (method : E1.Interval.Method) :
      Witness ⟨.burgers, .firstOrder, method.eulerIntegrator, .uniform dx⟩
  | muscl (dx : Float) (limiter : Limiter) (time : TimeIntegrator) :
      Witness ⟨.burgers, .muscl limiter, time, .uniform dx⟩
  | euler (gamma dx : Float) (method : E1.Interval.Method) :
      Witness ⟨.euler gamma, .firstOrder, method.eulerIntegrator, .uniform dx⟩
  | shadow (dx : Float) (method : E1.Interval.Method) :
      Witness ⟨.burgers, .firstOrder, method.eulerIntegrator, .uniform dx⟩

def Witness.family {p : Path} : Witness p → Family
  | .burgers .. => .burgersDyadic
  | .muscl .. => .musclDyadic
  | .euler .. => .eulerDyadic
  | .shadow .. => .burgersShadow

/-- The catalog key and accepted declaration serialized for each family. -/
def Family.binding : Family → String × Lean.Name
  | .burgersDyadic => ("U3-E1I-B-B", ``CFDLean.Exec.E1.Interval.checkSharedBurgers_sound)
  | .musclDyadic => ("KU5-D", ``CFDLean.Exec.E1.Interval.checkDirectMuscl_sound)
  | .eulerDyadic => ("U3-E1E-B", ``CFDLean.Exec.E1.Interval.checkSharedEuler_sound)
  | .burgersShadow => ("KU5-S", ``CFDLean.Exec.E1.Shadow.check_sound)

/-- Use the complete statement of the existing checker, specialized to this path.
The remaining input words, accepted report and run parameters stay quantified. -/
def Witness.Sound {p : Path} : Witness p → Prop
  | .burgers dx m => ∀ (precision count : Nat) (limits : E1.Interval.Limits),
      type_of% (@E1.Interval.checkSharedBurgers_sound m precision count limits dx)
  | .muscl dx l t => ∀ (count : Nat) (limits : E1.Interval.Limits),
      type_of% (@E1.Interval.checkDirectMuscl_sound l t count limits dx)
  | .euler gamma dx m => ∀ (count : Nat) (limits : E1.Interval.Limits) (cfl cflMax : Float),
      type_of% (@E1.Interval.checkSharedEuler_sound m count limits ⟨dx, gamma, cfl, cflMax⟩)
  | .shadow dx m => ∀ (precision : Nat) (claim : E1.Shadow.NormClaim),
      type_of% (@E1.Shadow.check_sound m precision claim dx)

theorem Witness.checker_sound {p : Path} (w : Witness p) : w.Sound := by
  cases w with
  | burgers dx m => exact fun p n b => @E1.Interval.checkSharedBurgers_sound m p n b dx
  | muscl dx l t => exact fun n b => @E1.Interval.checkDirectMuscl_sound l t n b dx
  | euler g dx m => exact fun n b c k => @E1.Interval.checkSharedEuler_sound m n b ⟨dx, g, c, k⟩
  | shadow dx m => exact fun p claim => @E1.Shadow.check_sound m p claim dx

/-- All four C2m families share this selection, independent of requests and budgets. -/
def witnesses : (p : Path) → List (Witness p)
  | ⟨.burgers, .firstOrder, .forwardEuler, .uniform dx⟩ =>
      [.burgers dx .forwardEuler, .shadow dx .forwardEuler]
  | ⟨.burgers, .firstOrder, .ssprk3, .uniform dx⟩ =>
      [.burgers dx .ssprk3, .shadow dx .ssprk3]
  | ⟨.burgers, .muscl l, t, .uniform dx⟩ => [.muscl dx l t]
  | ⟨.euler g, .firstOrder, .forwardEuler, .uniform dx⟩ => [.euler g dx .forwardEuler]
  | ⟨.euler g, .firstOrder, .ssprk3, .uniform dx⟩ => [.euler g dx .ssprk3]
  | _ => []

def available (p : Path) : List Family := (witnesses p).map Witness.family

theorem witness_mem {p : Path} (w : Witness p) : w ∈ witnesses p := by
  cases w with
  | burgers dx method => cases method <;> exact .head _
  | muscl dx limiter time => simp [witnesses]
  | euler gamma dx method => cases method <;> exact .head _
  | shadow dx method => cases method <;> exact .tail _ (.head _)

/-- Every displayed family has a path-indexed witness and every matching family is displayed. -/
theorem available_iff {p : Path} {family : Family} :
    family ∈ available p ↔ ∃ w : Witness p, w.family = family := by
  constructor
  · intro h
    obtain ⟨w, _, same⟩ := List.mem_map.mp h
    exact ⟨w, same⟩
  · rintro ⟨w, rfl⟩
    exact List.mem_map.mpr ⟨w, witness_mem w, rfl⟩

/-- Multiple qualified families on a single path still give at most one entry per family. -/
theorem available_nodup (p : Path) : (available p).Nodup := by
  rcases p with ⟨model, reconstruction, time, mesh⟩
  cases model <;> cases reconstruction <;> cases time <;> cases mesh <;>
    simp [available, witnesses, Witness.family]
  all_goals first
    | exact (by decide : [Family.burgersDyadic, Family.burgersShadow].Nodup)
    | exact (by decide : [Family.eulerDyadic].Nodup)

/-- Report one structural precondition which rules out the requested family. -/
def unavailableReason (p : Path) (f : Family) : Option String :=
  if f ∈ available p then none
  else some <| match p.mesh, f, p.model with
    | .explicit _, _, _ => "requires-uniform-mesh"
    | _, .eulerDyadic, .euler _ | _, .burgersDyadic, .burgers
    | _, .burgersShadow, .burgers =>
      match p.reconstruction with
      | .firstOrder => "requires-fe-or-ssprk3"
      | _ => "requires-first-order-reconstruction"
    | _, .musclDyadic, .burgers => "requires-muscl-reconstruction"
    | _, .eulerDyadic, _ => "requires-euler-model"
    | _, _, _ => "requires-burgers-model"

theorem unavailableReason_none_iff (p : Path) (f : Family) :
    unavailableReason p f = none ↔ ∃ w : Witness p, w.family = f := by
  by_cases h : f ∈ available p <;> simp [unavailableReason, h, ← available_iff]

/-- Retain the frozen FV1D-U result IDs in their original order. -/
def legacyRefinementIds (p : Path) : List String :=
  let m := match p.model with
    | .burgers => FV1DDriver.Model.burgers
    | .euler _ => FV1DDriver.Model.euler
    | .advection _ => FV1DDriver.Model.advection
  FV1DDriver.refinementIds m p.reconstruction p.time p.mesh

end CFDLean.Exec.FV.Contracts.Certification
