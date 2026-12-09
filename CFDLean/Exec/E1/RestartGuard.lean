import CFDLean.Exec.E1.DyadicInterval
import CFDLean.Schemes.Burgers.RestartContraction

namespace CFDLean.Exec.E1.Restart

open CFDLean.Burgers.Rusanov CFDLean.Periodic

def absRange (lo hi : ℚ) : Option Interval.Dyadic :=
  (Interval.round 80 (if lo ≤ 0 ∧ 0 ≤ hi then 0 else min |lo| |hi|) (max |lo| |hi|)).toOption

theorem absRange_sound {lo hi : ℚ} {r : Interval.Dyadic} (h : absRange lo hi = some r)
    {x : ℝ} (hx : x ∈ Set.Icc (lo : ℝ) (hi : ℝ)) : r.Contains |x| := by
  unfold absRange at h
  have lower : (↑(if lo ≤ 0 ∧ 0 ≤ hi then (0 : ℚ) else min |lo| |hi|) : ℝ) ≤ |x| := by
    split
    · simp
    next hc =>
      push Not at hc
      simp only [Rat.cast_min, Rat.cast_abs]
      by_cases hl : lo ≤ 0
      · have hh : (hi : ℝ) < 0 := by exact_mod_cast hc hl
        have h₁ : x ≤ 0 := hx.2.trans hh.le
        exact (min_le_right _ _).trans (by rw [abs_of_nonpos hh.le, abs_of_nonpos h₁]; linarith [hx.2])
      · have hl' : 0 ≤ (lo : ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge hl))
        exact (min_le_left _ _).trans (by
          rw [abs_of_nonneg hl', abs_of_nonneg (hl'.trans hx.1)]; exact hx.1)
  have upper : |x| ≤ (↑(max |lo| |hi|) : ℝ) := by
    simp only [Rat.cast_max, Rat.cast_abs]
    exact abs_le.mpr ⟨(abs_le.mp (le_max_left |(lo : ℝ)| |(hi : ℝ)|)).1.trans hx.1,
      hx.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have enc := Interval.round_encloses 80 lower upper
  cases hrs : Interval.round 80 (if lo ≤ 0 ∧ 0 ≤ hi then 0 else min |lo| |hi|) (max |lo| |hi|) with
  | error e => simp [hrs, Except.toOption] at h
  | ok r' =>
    simp [hrs, Except.toOption] at h
    simpa [hrs, h, Interval.Encloses] using enc

def tilt (lo hi : ℚ) (d : Interval.Dyadic) : ℚ :=
  max (max 0 (if lo ≤ 0 then -d.lo else 0)) (if 0 ≤ hi then d.hi else 0)

def edgeBound (lo hi left right : ℚ) : Option ℚ := do
  let a ← absRange lo hi
  let b ← absRange left right
  let speed := max a.hi b.hi
  if a.hi < b.lo then
    some speed
  else
    let d ← (Interval.round 80 (lo-right) (hi-left)).toOption
    some (speed + tilt lo hi d)

theorem edgeBound_sound {lo hi left right bound : ℚ}
    (h : edgeBound lo hi left right = some bound) :
    CenterSlope lo hi left right bound := by
  unfold edgeBound at h
  cases ha : absRange lo hi with
  | none => simp [ha] at h
  | some a =>
    cases hb : absRange left right with
    | none => simp [ha, hb] at h
    | some b =>
      simp only [ha, hb, bind, Option.bind] at h
      have speed : ∀ x ∈ Set.Icc (lo : ℝ) (hi : ℝ),
          ∀ z ∈ Set.Icc (left : ℝ) (right : ℝ), waveSpeed x z ≤ (↑(max a.hi b.hi) : ℝ) := by
        intro x hx z hz
        rw [waveSpeed, Rat.cast_max]
        exact max_le_max (absRange_sound ha hx).2 (absRange_sound hb hz).2
      split at h
      next skip =>
        simp only [Option.some.injEq] at h
        rw [← h, ← add_zero (↑(max a.hi b.hi) : ℝ)]
        apply centerSlope_of_bounds le_rfl speed
        intro z hz
        left
        intro x hx
        have lt : (a.hi : ℝ) < (b.lo : ℝ) := by exact_mod_cast skip
        exact (absRange_sound ha hx).2.trans (lt.le.trans (absRange_sound hb hz).1)
      next =>
        cases hd : Interval.round 80 (lo-right) (hi-left) with
        | error e => simp [hd, Except.toOption] at h
        | ok d =>
          simp only [hd, Except.toOption, Option.some.injEq] at h
          rw [← h, Rat.cast_add]
          refine centerSlope_of_bounds ?_ speed ?_
          · unfold tilt
            exact_mod_cast (le_max_left (0:ℚ) _).trans (le_max_left _ _)
          · intro z hz
            right
            have hd' (x : ℝ) (hx : x ∈ Set.Icc (lo : ℝ) (hi : ℝ)) : d.Contains (x-z) := by
              have enc := Interval.round_encloses 80 (lo := lo-right) (hi := hi-left) (v := x-z)
                (by simp only [Rat.cast_sub]; linarith [hx.1, hz.2])
                (by simp only [Rat.cast_sub]; linarith [hx.2, hz.1])
              simpa [hd, Interval.Encloses] using enc
            constructor
            · intro x hx hp
              have hh : 0 ≤ hi := by exact_mod_cast hp.trans hx.2
              have t : d.hi ≤ tilt lo hi d := by
                unfold tilt
                simp only [ite_eq_left hh]
                exact le_max_right _ _
              exact (hd' x hx).2.trans (by exact_mod_cast t)
            · intro x hx hn
              have hl : lo ≤ 0 := by exact_mod_cast hx.1.trans hn
              have t : -d.lo ≤ tilt lo hi d := by
                unfold tilt
                simp only [ite_eq_left hl]
                exact (le_max_right _ _).trans (le_max_left _ _)
              have t' : (-(d.lo : ℝ)) ≤ (tilt lo hi d : ℝ) := by exact_mod_cast t
              linarith [(hd' x hx).1]

def cellGuard {n : ℕ} (g : Grid (Fin n)) (rate : ℚ)
    (lo hi : Fin n → ℚ) (i : Fin n) : Option Bool := do
  let l ← edgeBound (lo i) (hi i) (lo (g.prev i)) (hi (g.prev i))
  let r ← edgeBound (lo i) (hi i) (lo (g.next i)) (hi (g.next i))
  return decide (rate * (l+r) ≤ 2)

def guard {n : ℕ} (g : Grid (Fin n)) (rate : ℚ) (lo hi : Fin n → ℚ) : Bool :=
  decide (∀ i, cellGuard g rate lo hi i = some true)

theorem guard_monotone {n : ℕ} (g : Grid (Fin n)) {dx dt : ℚ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (lo hi : Fin n → ℚ)
    (h : guard g (dt/dx) lo hi = true) :
    MonotoneOn (eulerStep g (dx : ℝ) (dt : ℝ))
      (Set.Icc (fun i => (lo i : ℝ)) (fun i => (hi i : ℝ))) := by
  have all : ∀ i, cellGuard g (dt/dx) lo hi i = some true := of_decide_eq_true h
  let left (i : Fin n) := edgeBound (lo i) (hi i) (lo (g.prev i)) (hi (g.prev i))
  let right (i : Fin n) := edgeBound (lo i) (hi i) (lo (g.next i)) (hi (g.next i))
  have ok i : ∃ l r, left i = some l ∧ right i = some r ∧ dt/dx*(l+r) ≤ 2 := by
    have hc := all i
    change (do let l ← left i; let r ← right i; return decide (dt/dx*(l+r) ≤ 2)) =
      some true at hc
    cases hl : left i with
    | none => simp [hl] at hc
    | some l =>
      cases hr : right i with
      | none => simp [hl, hr] at hc
      | some r =>
        simp [hl, hr] at hc
        exact ⟨l,r,rfl,rfl,hc⟩
  apply guarded_euler_monotone g (by exact_mod_cast hdx) (by exact_mod_cast hdt) _ _
    (fun i => ((left i).getD 0 : ℝ)) (fun i => ((right i).getD 0 : ℝ))
  · intro i
    obtain ⟨l,_,hl,_,_⟩ := ok i
    simpa [hl] using edgeBound_sound hl
  · intro i
    obtain ⟨_,r,_,hr,_⟩ := ok i
    simpa [hr] using edgeBound_sound hr
  · intro i
    obtain ⟨l,r,hl,hr,hc⟩ := ok i
    simp [hl, hr]
    exact_mod_cast hc

theorem guard_contraction {n : ℕ} (g : Grid (Fin n)) {dx dt : ℚ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (lo hi : Fin n → ℚ)
    (h : guard g (dt/dx) lo hi = true)
    {u v : Fin n → ℝ}
    (hu : u ∈ Set.Icc (fun i => (lo i : ℝ)) (fun i => (hi i : ℝ)))
    (hv : v ∈ Set.Icc (fun i => (lo i : ℝ)) (fun i => (hi i : ℝ))) :
    Time.l1Distance (eulerStep g (dx : ℝ) (dt : ℝ) u)
      (eulerStep g (dx : ℝ) (dt : ℝ) v) ≤ Time.l1Distance u v :=
  product_l1_contraction _ _ _ (guard_monotone g hdx hdt lo hi h)
    (fun w _ => eulerStep_sum g _ _ (by exact_mod_cast hdx.ne') w) hu hv

end CFDLean.Exec.E1.Restart
