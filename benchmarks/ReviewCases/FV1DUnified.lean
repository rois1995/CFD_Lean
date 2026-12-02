import CFDLean.Exec.FV1DUnifiedSSP
import CFDLean.Exec.E1.ExactStep
import Init.Data.Nat.Sqrt.Basic

/-! Exact FV1D-U replay through the array kernels over ℚ. The prescribed-speed
smooth sweep and fallback stress are oracle-only controls. -/

namespace ReviewCases.FV1DUnified

open CFDLean.Exec
open CFDLean.Exec.FV1D
open scoped CFDLean.Exec.E1

local instance : ScalarSign ℚ where
  isPos x := decide (0 < x)

/-- All square roots evaluated by the physical rational fixtures are exact. -/
private def squareRoot (q : ℚ) : ℚ :=
  let r := (Nat.sqrt q.num.toNat : ℚ) / (Nat.sqrt q.den : ℚ)
  if r * r == q then r else panic! "expected a rational square"

private def valid (γ : ℚ) (q : EulerState ℚ) : Bool := decide (0 < q 0 ∧ 0 < pressure 1 2 γ q)

private def rows (u : Array (EulerState ℚ)) : Array (Array ℚ) :=
  u.map fun q => #[q 0, q 1, q 2]

private def totals (w : Array ℚ) (u : Array (EulerState ℚ)) : Array ℚ :=
  #[0, 1, 2].map fun k : Fin 3 => (Array.zipWith (fun h q => h * q k) w u).sum

private def limiters : List Limiter := [.none, .minmod, .mc, .superbee, .vanLeer, .vanAlbada]
private def methods : List (ReconstructionOption ℚ) := .firstOrder :: limiters.map .muscl

private def allRawAdmissible (r : ReconstructionOption ℚ) (γ : ℚ) (w : Array ℚ)
    (u : Array (EulerState ℚ)) : Bool :=
  (List.ofFn fun i : Fin u.size =>
    let pair := eulerSelectedPair r (fun _ => true) w u i
    valid γ pair.1 && valid γ pair.2).all id

private def contactRows (a b : ℚ) : Array (Array ℚ) :=
  #[#[a, 0, 1/2], #[b, 0, 1/2], #[a, 0, 1/2], #[b, 0, 1/2]]

private def contact (r : ReconstructionOption ℚ) : Bool :=
  let w : Array ℚ := #[320/121, 105/169, 320/121, 105/169]
  let mesh := MeshOption.explicit w
  let u := #[triple (64/169) 0 (1/2), triple (441/121) 0 (1/2),
    triple (64/169) 0 (1/2), triple (441/121) 0 (1/2)]
  let run (s : TimeIntegrator) := eulerStep r s mesh 2 squareRoot (valid 2) (53760/173641)
  let y₁ := run .forwardEuler u
  let z₂ := run .forwardEuler y₁
  let y₂ := eulerBlend (3/4) u (1/4) z₂
  let z₃ := run .forwardEuler y₂
  let rk₂ := run .ssprk2 u
  let rk₃ := run .ssprk3 u
  rows y₁ == contactRows 1 1 && rows z₂ == contactRows 1 1 &&
    rows y₂ == contactRows (361/676) (361/121) && rows z₃ == contactRows (11899/12844) (3019/2299) &&
    rows rk₂ == contactRows (233/338) (281/121) && rows rk₃ == contactRows (4777/6422) (14417/6897) &&
    [u, y₁, z₂, y₂, z₃, rk₂, rk₃].all (fun v => totals w v == #[133570/20449, 0, 66785/20449]) &&
    [u, y₁, y₂].all (allRawAdmissible r 2 w)

#guard methods.all contact

private def graded : Array ℚ := #[1, 3/2, 1, 1/2]
private def testMeshes : List (MeshOption ℚ) := [.uniform 1, .explicit graded]

private def constantEuler (r : ReconstructionOption ℚ) (mesh : MeshOption ℚ) : Bool :=
  let u := Array.replicate 4 (triple (7 : ℚ) 7 16)
  let w := mesh.toWidths u.size
  let γ : ℚ := 7/5
  let run (s : TimeIntegrator) := eulerStep r s mesh γ squareRoot (valid γ) (1/16)
  let y₁ := run .forwardEuler u
  let z₂ := run .forwardEuler y₁
  let y₂ := eulerBlend (3/4) u (1/4) z₂
  let z₃ := run .forwardEuler y₂
  [u, y₁, z₂, y₂, z₃, run .ssprk2 u, run .ssprk3 u].all
      (fun v => rows v == rows u && totals w v == #[28, 28, 64]) &&
    [u, y₁, y₂].all (allRawAdmissible r γ w)

#guard testMeshes.all fun m => (methods ++ [ReconstructionOption.wenoJS5 (1 : ℚ)]).all fun r => constantEuler r m

private def pinnedMinmod : Bool :=
  let u := #[triple (1 : ℚ) (-3) 5, triple 1 (-2) 3, triple 1 (-1) 3]
  let w : Array ℚ := #[1, 1, 1]
  let i : Fin u.size := ⟨1, by decide⟩
  let raw := eulerMusclCell .minmod (fun _ => true) w u i
  let chosen := eulerMusclCell .minmod (valid 2) w u i
  let accepted := eulerCell .minmod 1 (valid 2) w u i
  pressure 1 2 2 raw.1 == -1/8 && pressure 1 2 2 raw.2 == 15/8 &&
    rows #[chosen.1, chosen.2] == #[#[1, -2, 3], #[1, -2, 3]] &&
    rows #[chosen.1, chosen.2] == rows #[accepted.1, accepted.2]

#guard pinnedMinmod

private def totalScalar (w u : Array ℚ) : ℚ := (Array.zipWith (· * ·) w u).sum

private def scalarStages (r : ReconstructionOption ℚ) (mesh : MeshOption ℚ) (u : Array ℚ)
    (rk₃ : Bool) : List (Array ℚ) :=
  let run (s : TimeIntegrator) := burgersStep r s mesh (1/16)
  let y₁ := run .forwardEuler u
  let z₂ := run .forwardEuler y₁
  if rk₃ then
    let y₂ := axpby (3/4) u (1/4) z₂
    [y₁, z₂, y₂, run .forwardEuler y₂, run .ssprk3 u]
  else [y₁, z₂, run .ssprk2 u]

private def scalarSweep (mesh : MeshOption ℚ) (t : ℚ) : Bool :=
  let u : Array ℚ := #[0, 1/4, 0, -1/4]
  let w := mesh.toWidths u.size
  (scalarStages .firstOrder mesh u false ++ scalarStages .firstOrder mesh u true ++
    scalarStages (.wenoJS5 1) mesh u false).all fun v => totalScalar w v == t

#guard scalarSweep (.uniform 1) 0
#guard scalarSweep (.explicit graded) (1/4)
#guard (burgersStep .firstOrder .ssprk2 (.explicit graded) (1/16 : ℚ) #[0, 1/4, 0, -1/4])[0]? == some (47/2359296)
#guard (burgersStep (.wenoJS5 1) .forwardEuler (.uniform 1) (1/16 : ℚ) #[0, 1/4, 0, -1/4])[1]? ==
  some (13101135240449/52528384210400)
#guard
  let v := burgersStep (.wenoJS5 1) .ssprk2 (.uniform 1) (1/16 : ℚ) #[0, 1/4, 0, -1/4]
  (v[1]? : Option ℚ) == (v[3]? : Option ℚ).map (fun q => -q)

private def scalarConstant (mesh : MeshOption ℚ) : Bool :=
  let u := Array.replicate 4 (1/4 : ℚ)
  let w := mesh.toWidths u.size
  (scalarStages .firstOrder mesh u false ++ scalarStages .firstOrder mesh u true ++
    scalarStages (.wenoJS5 1) mesh u false).all fun v => v == u && totalScalar w v == 1

#guard testMeshes.all scalarConstant

-- A nonconstant MUSCL field also exercises both mesh branches of Burgers dispatch.
#guard
  let u : Array ℚ := #[0, 1/4, 0, -1/4]
  burgersStep (.muscl .mc) .ssprk3 (.uniform 1) (1/16) u == limiterSsprk3StepArray .mc 1 (1/16) u &&
    burgersStep (.muscl .mc) .ssprk3 (.explicit graded) (1/16) u ==
      nuLimiterSsprk3StepArray .mc (1/16) graded u

end ReviewCases.FV1DUnified
