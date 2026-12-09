import CFDLean.Exec.FV.Contracts.EulerMinmodUpdate

namespace CFDLean.Verification.ContractsC1bUpdate

open CFDLean.Exec CFDLean.Exec.FV

private def absolute (x : Rat) := max x (-x)
private def width {n : Nat} (_ : Fin n) : Rat := 1
private def unitInterval (u : Rat) : Prop := 0 ≤ u ∧ u ≤ 1

private def f (u : Rat) := u*u*(3-2*u)
private def absDerivative (u : Rat) := absolute (6*u*(1-u))
private def rate (u v : Rat) :=
  max (1/4) (if min u v ≤ 1/2 ∧ 1/2 ≤ max u v then
      max (3/2) (max (absDerivative u) (absDerivative v))
    else max (absDerivative u) (absDerivative v))
private def nonlinear : Model Rat Rat Rat where
  zero := 0
  add := (· + ·)
  sub := (· - ·)
  scale := (· * ·)
  flux := fun a u => a * f u
  speed := fun a u v => absolute a * rate u v
  admissible := unitInterval
  testAdmissible := fun u => decide (0 ≤ u ∧ u ≤ 1)

-- The two traces are mean ± delta. Clipping gives a pair in [0,1] for every mean in [0,1].
private def boundedRecon {n : Nat} : ScalarReconstruction (Periodic1D.mesh (width (n := n)) 1) :=
  fun values c side =>
    let u := values c
    let room := min u (1-u)
    let delta := min room (max (-room) ((values (nextIdx c) - values (prevIdx c)) / 2))
    if side.2 then u + delta else u - delta

private def t2 := Periodic1D.advancePeriodic (width (n := 4)) 1 nonlinear (scalarComponents Rat)
  boundedRecon (fun i => #[i]) (rusanov nonlinear (1/2)) 0 (3/4) (#v[(0 : Rat), 1/2, 1, 1/2].get)

example : rate 0 0 = 1/4 ∧ rate 1 1 = 1/4 ∧ (3/4 : Rat) * (1/4+1/4) < 1/2 := by decide +kernel
example : let u := #v[(0 : Rat), 1/2, 1, 1/2].get
          boundedRecon u 1 (1,false) = 0 ∧ boundedRecon u 1 (1,true) = 1 ∧
          boundedRecon u 3 (3,false) = 1 ∧ boundedRecon u 3 (3,true) = 0 := by decide +kernel
example : t2 = #v[0, -(1/4), 1, 5/4] := by decide +kernel

example : rate 0 1 = 3/2 ∧ (3/4 : Rat)*(1/4 + 3/2) = 21/16 ∧
          (1 : Rat) < 21/16 := by decide +kernel

noncomputable section

open CFDLean.Exec.FV.Contracts

private def rest (r : ℝ) : CFDLean.Vector 3 := ![r, 0, r/2]
private def field : Fin 3 → CFDLean.Vector 3 := ![rest 1, rest 2, rest 3]

private theorem pairs (c : Fin 3) : uniformEulerPair 2 field c =
    (![ (rest 1, rest 1), (rest (3/2), rest (5/2)), (rest 3, rest 3) ] : Fin 3 → _) c := by
  fin_cases c <;> apply Prod.ext <;> funext k <;> fin_cases k <;>
    norm_num [uniformEulerPair, EulerTraces.select, EulerTraces.admissible, FV1D.pressure,
      EulerTraces.raw, EulerTraces.slope, Scalar.minmod, Scalar.min, show (Scalar.max : ℝ → ℝ → ℝ) = max from rfl, max_def, field, rest,
      nextIdx, prevIdx, Matrix.cons_val_two]

private theorem restRate (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (eulerModel 2).speed 1 (rest a) (rest b) = 1 := by
  have sound (r : ℝ) (hr : 0 < r) : 2*(r/2)/r = 1 := by field_simp [hr.ne']
  change |(1 : ℝ)| * (FV1D.euler 1 2 (2 : ℝ) abs Real.sqrt max).speed (rest a) (rest b) = 1
  simp [FV1D.euler, FV1D.pressure, rest, Matrix.cons_val_two, show (2 : ℝ)-1 = 1 by norm_num,
    sound _ ha, sound _ hb]

example : eulerMinmodCFL 2 1 (1/2) field := by
  intro c
  simp only [euler_minmod_selected 2 1 (by norm_num), pairs, Bool.false_eq_true, ite_false, ite_true]
  fin_cases c <;> norm_num [prevIdx, nextIdx, Matrix.cons_val_two, restRate]

private theorem restFace (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    rusanov (eulerModel 2) (1/2) 1 (rest a) (rest b) =
      ![(a-b)/2, (a+b)/4, (a-b)/4] := by
  let m := Exec.FV1D.euler 1 2 (2 : ℝ) abs Real.sqrt max
  have flux (r : ℝ) : m.flux (rest r) = ![0, r/2, 0] := by
    funext k
    fin_cases k
    · rfl
    · change 0*(0/r) + (2-1)*(r/2-0*0/(2*r)) = r/2
      ring
    · change (r/2+(2-1)*(r/2-0*0/(2*r)))*(0/r) = 0
      ring
  have rate : m.speed (rest a) (rest b) = 1 := by
    have h := restRate a b ha hb
    change |(1 : ℝ)| * m.speed (rest a) (rest b) = 1 at h
    simpa using h
  rw [euler_unitFace]
  change ((1/2 : ℝ) • (m.flux (rest a) + m.flux (rest b))) -
    (m.speed (rest a) (rest b) * (1/2)) • (rest b - rest a) = _
  rw [flux, flux, rate]
  funext k
  fin_cases k <;> simp [rest, Matrix.cons_val_two] <;> ring

private theorem center_step : eulerMinmodStep 2 1 (1/2) field 1 = ![2, -(3/8), 1] := by
  rw [eulerMinmodStep, advance_reconstructed_cell _ _ _ _ _ _ _ _ _ _ (eulerOps 2)]
  change field 1 - ((1/2 : ℝ)/1) •
    (rusanov _ _ _ (eulerMinmodTrace 2 1 field 1 true) (eulerMinmodTrace 2 1 field (nextIdx 1) false) -
     rusanov _ _ _ (eulerMinmodTrace 2 1 field (prevIdx 1) true) (eulerMinmodTrace 2 1 field 1 false)) = _
  simp only [euler_minmod_selected 2 1 (by norm_num), pairs, Bool.false_eq_true, ite_false, ite_true]
  change rest 2 - ((1/2 : ℝ)/1) • (rusanov _ _ _ (rest (5/2)) (rest 3) -
    rusanov _ _ _ (rest 1) (rest (3/2))) = _
  rw [restFace _ _ (by norm_num) (by norm_num), restFace _ _ (by norm_num) (by norm_num)]
  funext k
  fin_cases k <;> norm_num [rest, Matrix.cons_val_two]

example (c : Fin 3) : (Euler1D.decode (field c)).Admissible 2 := by
  fin_cases c <;> norm_num [field, rest, Euler1D.decode, Conservative.Admissible,
    Conservative.pressure, squareSum, Matrix.cons_val_two]

example : (Euler1D.decode (eulerMinmodStep 2 1 (1/2) field 1)).Admissible 2 := by
  rw [center_step]
  norm_num [Euler1D.decode, Conservative.Admissible, Conservative.pressure, squareSum, Matrix.cons_val_two]

end
end CFDLean.Verification.ContractsC1bUpdate
