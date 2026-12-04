import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounded dyadic enclosures for the E1I-B arithmetic backend. -/

namespace CFDLean.Exec.E1.Interval

inductive Failure where
  | invalidParameters | nonfinite | shape | resourceLimit | undefinedDivision
  | endpointLimit | wordBinding | widthBudget | errorBudget
  | undecidedSign
  deriving DecidableEq, Repr

private def scale (p : Nat) : ℚ := 2 ^ p

private theorem scale_pos (p : Nat) : 0 < scale p := by
  unfold scale
  positivity

/-- Both endpoints have a common power-of-two denominator. -/
structure Dyadic where
  precision : Nat
  lower : ℤ
  upper : ℤ
  ordered : lower ≤ upper

def Dyadic.lo (x : Dyadic) : ℚ := x.lower / scale x.precision
def Dyadic.hi (x : Dyadic) : ℚ := x.upper / scale x.precision

theorem Dyadic.lo_le_hi (x : Dyadic) : x.lo ≤ x.hi :=
  div_le_div_of_nonneg_right (by exact_mod_cast x.ordered) (scale_pos _).le

def Dyadic.Contains (x : Dyadic) (r : ℝ) : Prop := (x.lo : ℝ) ≤ r ∧ r ≤ (x.hi : ℝ)

abbrev Result := Except Failure Dyadic

/-- A failed computation supplies no enclosure. This relation makes inclusion conditional on success. -/
def Encloses (x : Result) (v : ℝ) : Prop :=
  match x with
  | .error _ => True
  | .ok i => i.Contains v

@[irreducible] private def endpointCap : ℚ := ((1 : Nat) <<< 1024 : Nat)

private def checked (i : Dyadic) : Result :=
  if |i.lo| ≤ endpointCap ∧ |i.hi| ≤ endpointCap then .ok i else .error .endpointLimit

private theorem checked_sound {i : Dyadic} {v : ℝ} (h : i.Contains v) : Encloses (checked i) v := by
  unfold checked
  split <;> simp [Encloses, h]

/-- Outward rounding to grid spacing 2⁻ᵖ. -/
def round (p : Nat) (lo hi : ℚ) : Result :=
  let lower := ⌊lo * scale p⌋
  let upper := ⌈hi * scale p⌉
  if h : lower ≤ upper then checked ⟨p, lower, upper, h⟩ else .error .invalidParameters

theorem round_encloses (p : Nat) {lo hi : ℚ} {v : ℝ} (hl : (lo : ℝ) ≤ v) (hh : v ≤ (hi : ℝ)) :
    Encloses (round p lo hi) v := by
  unfold round
  dsimp only
  split
  · apply checked_sound
    have low : (↑⌊lo * scale p⌋ : ℚ) / scale p ≤ lo :=
      (div_le_iff₀ (scale_pos p)).2 (Int.floor_le _)
    have high : hi ≤ (↑⌈hi * scale p⌉ : ℚ) / scale p :=
      (le_div_iff₀ (scale_pos p)).2 (Int.le_ceil _)
    constructor
    · exact (Rat.cast_le.mpr low).trans hl
    · exact hh.trans (Rat.cast_le.mpr high)
  · trivial

/-- Preserve a decoded word as an exact singleton on the binary64 grid. -/
def singleton (q : ℚ) : Result :=
  let n := ⌊q * scale 1074⌋
  if (n : ℚ) / scale 1074 = q then checked ⟨1074, n, n, le_rfl⟩ else .error .invalidParameters

theorem singleton_encloses (q : ℚ) : Encloses (singleton q) (q : ℝ) := by
  unfold singleton
  dsimp only
  split
  next h =>
    apply checked_sound
    simp [Dyadic.Contains, Dyadic.lo, Dyadic.hi, h]
  · trivial

theorem singleton_endpoints {q : ℚ} {i : Dyadic} (h : singleton q = .ok i) : i.lo = q ∧ i.hi = q := by
  unfold singleton at h
  dsimp only at h
  split at h
  next eq =>
    unfold checked at h
    split at h
    · injection h with h
      subst i
      exact ⟨eq, eq⟩
    · contradiction
  · contradiction

private def roundCorners (p : Nat) (ac ad bc bd : ℚ) : Result :=
  round p (min (min ac ad) (min bc bd)) (max (max ac ad) (max bc bd))

def add (p : Nat) (x y : Dyadic) : Result := round p (x.lo + y.lo) (x.hi + y.hi)
def sub (p : Nat) (x y : Dyadic) : Result := round p (x.lo - y.hi) (x.hi - y.lo)
def neg (p : Nat) (x : Dyadic) : Result := round p (-x.hi) (-x.lo)
def mul (p : Nat) (x y : Dyadic) : Result := roundCorners p (x.lo*y.lo) (x.lo*y.hi) (x.hi*y.lo) (x.hi*y.hi)
def div (p : Nat) (x y : Dyadic) : Result :=
  if y.hi < 0 ∨ 0 < y.lo then roundCorners p (x.lo/y.lo) (x.lo/y.hi) (x.hi/y.lo) (x.hi/y.hi)
  else .error .undefinedDivision

def absolute (p : Nat) (x : Dyadic) : Result :=
  round p (if x.lo ≤ 0 ∧ 0 ≤ x.hi then 0 else min |x.lo| |x.hi|) (max |x.lo| |x.hi|)

def maximum (p : Nat) (x y : Dyadic) : Result := round p (max x.lo y.lo) (max x.hi y.hi)

theorem add_encloses (p : Nat) {x y : Dyadic} {a b : ℝ} (ha : x.Contains a) (hb : y.Contains b) :
    Encloses (add p x y) (a + b) := by
  apply round_encloses <;> simp only [Rat.cast_add]
  exacts [add_le_add ha.1 hb.1, add_le_add ha.2 hb.2]

theorem sub_encloses (p : Nat) {x y : Dyadic} {a b : ℝ} (ha : x.Contains a) (hb : y.Contains b) :
    Encloses (sub p x y) (a - b) := by
  apply round_encloses <;> simp only [Rat.cast_sub]
  exacts [sub_le_sub ha.1 hb.2, sub_le_sub ha.2 hb.1]

theorem neg_encloses (p : Nat) {x : Dyadic} {a : ℝ} (ha : x.Contains a) :
    Encloses (neg p x) (-a) := by
  apply round_encloses <;> simp only [Rat.cast_neg]
  exacts [neg_le_neg ha.2, neg_le_neg ha.1]

theorem maximum_encloses (p : Nat) {x y : Dyadic} {a b : ℝ} (ha : x.Contains a) (hb : y.Contains b) :
    Encloses (maximum p x y) (max a b) := by
  apply round_encloses <;> simp only [Rat.cast_max]
  exacts [max_le_max ha.1 hb.1, max_le_max ha.2 hb.2]

theorem absolute_encloses (p : Nat) {x : Dyadic} {a : ℝ} (ha : x.Contains a) :
    Encloses (absolute p x) |a| := by
  unfold absolute
  apply round_encloses
  · split
    · simp [abs_nonneg]
    · rename_i h
      push Not at h
      simp only [Rat.cast_min, Rat.cast_abs]
      by_cases hl : x.lo ≤ 0
      · have hh : (x.hi : ℝ) < 0 := by exact_mod_cast h hl
        rw [abs_of_neg (ha.2.trans_lt hh), abs_of_neg hh]
        exact (min_le_right _ _).trans (neg_le_neg ha.2)
      · have hl' : 0 < (x.lo : ℝ) := by exact_mod_cast lt_of_not_ge hl
        rw [abs_of_pos (hl'.trans_le ha.1), abs_of_pos hl']
        exact (min_le_left _ _).trans ha.1
  · simp only [Rat.cast_max, Rat.cast_abs]
    apply abs_le.mpr
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans ha.1),
      ha.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

private theorem mul_segment {a l u c : ℝ} (hl : l ≤ a) (hu : a ≤ u) :
    min (l*c) (u*c) ≤ a*c ∧ a*c ≤ max (l*c) (u*c) := by
  rcases le_total 0 c with h | h
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl h),
      (mul_le_mul_of_nonneg_right hu h).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu h),
      (mul_le_mul_of_nonpos_right hl h).trans (le_max_left _ _)⟩

private theorem mul_corners {a b l u v w : ℝ} (ha : l ≤ a ∧ a ≤ u) (hb : v ≤ b ∧ b ≤ w) :
    min (min (l*v) (l*w)) (min (u*v) (u*w)) ≤ a*b ∧
    a*b ≤ max (max (l*v) (l*w)) (max (u*v) (u*w)) := by
  have ha' := mul_segment (c := b) ha.1 ha.2
  have hl := mul_segment (c := l) hb.1 hb.2
  have hu := mul_segment (c := u) hb.1 hb.2
  rw [mul_comm v l, mul_comm w l, mul_comm b l] at hl
  rw [mul_comm v u, mul_comm w u, mul_comm b u] at hu
  exact ⟨(min_le_min hl.1 hu.1).trans ha'.1, ha'.2.trans (max_le_max hl.2 hu.2)⟩

theorem mul_encloses (p : Nat) {x y : Dyadic} {a b : ℝ} (ha : x.Contains a) (hb : y.Contains b) :
    Encloses (mul p x y) (a*b) := by
  have h := mul_corners ha hb
  apply round_encloses <;> simp only [Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  exacts [h.1, h.2]

theorem divisor_ne_zero {y : Dyadic} {b : ℝ} (hb : y.Contains b) (h : y.hi < 0 ∨ 0 < y.lo) : b ≠ 0 := by
  rcases h with h | h
  · exact ne_of_lt (hb.2.trans_lt (by exact_mod_cast h))
  · exact ne_of_gt ((show 0 < (y.lo : ℝ) by exact_mod_cast h).trans_le hb.1)

theorem div_encloses (p : Nat) {x y : Dyadic} {a b : ℝ} (ha : x.Contains a) (hb : y.Contains b) :
    Encloses (div p x y) (a/b) := by
  unfold div
  split
  next h =>
    have invBounds : (y.hi : ℝ)⁻¹ ≤ b⁻¹ ∧ b⁻¹ ≤ (y.lo : ℝ)⁻¹ := by
      rcases h with h | h
      · have hh : (y.hi : ℝ) < 0 := by exact_mod_cast h
        have bb := hb.2.trans_lt hh
        exact ⟨(inv_le_inv_of_neg hh bb).2 hb.2, (inv_le_inv_of_neg bb (hb.1.trans_lt bb)).2 hb.1⟩
      · have hl : 0 < (y.lo : ℝ) := by exact_mod_cast h
        exact ⟨inv_anti₀ (hl.trans_le hb.1) hb.2, inv_anti₀ hl hb.1⟩
    have hc := mul_corners ha invBounds
    simp only [div_eq_mul_inv] at *
    apply round_encloses <;> simp only [Rat.cast_min, Rat.cast_max, Rat.cast_mul, Rat.cast_inv]
    · simpa only [min_comm ((x.lo : ℝ) * (y.lo : ℝ)⁻¹), min_comm ((x.hi : ℝ) * (y.lo : ℝ)⁻¹)] using hc.1
    · simpa only [max_comm ((x.lo : ℝ) * (y.lo : ℝ)⁻¹), max_comm ((x.hi : ℝ) * (y.lo : ℝ)⁻¹)] using hc.2
  · trivial

inductive Decision where
  | yes | no | undecided
  deriving DecidableEq, Repr

def compareLE (x y : Dyadic) : Decision :=
  if x.hi ≤ y.lo then .yes else if y.hi < x.lo then .no else .undecided

def compareLT (x y : Dyadic) : Decision :=
  if x.hi < y.lo then .yes else if y.hi ≤ x.lo then .no else .undecided

def positive (x : Dyadic) : Decision :=
  compareLT ⟨0, 0, 0, le_rfl⟩ x

theorem compareLE_sound {x y : Dyadic} {a b : ℝ} (ha : x.Contains a) (hb : y.Contains b) :
    match compareLE x y with
    | .yes => a ≤ b
    | .no => ¬a ≤ b
    | .undecided => True := by
  by_cases h : x.hi ≤ y.lo
  · simp [compareLE, h]
    exact ha.2.trans ((Rat.cast_le.mpr h).trans hb.1)
  · by_cases h' : y.hi < x.lo
    · simp [compareLE, h, h']
      exact hb.2.trans_lt ((Rat.cast_lt.mpr h').trans_le ha.1)
    · simp [compareLE, h, h']

theorem compareLT_sound {x y : Dyadic} {a b : ℝ} (ha : x.Contains a) (hb : y.Contains b) :
    match compareLT x y with
    | .yes => a < b
    | .no => ¬a < b
    | .undecided => True := by
  by_cases h : x.hi < y.lo
  · simp [compareLT, h]
    exact ha.2.trans_lt ((Rat.cast_lt.mpr h).trans_le hb.1)
  · by_cases h' : y.hi ≤ x.lo
    · simp [compareLT, h, h']
      exact hb.2.trans ((Rat.cast_le.mpr h').trans ha.1)
    · simp [compareLT, h, h']

theorem positive_sound {x : Dyadic} {a : ℝ} (ha : x.Contains a) :
    match positive x with
    | .yes => 0 < a
    | .no => ¬0 < a
    | .undecided => True := by
  have hz : (Dyadic.mk 0 0 0 le_rfl).Contains (0 : ℝ) := by
    simp [Dyadic.Contains, Dyadic.lo, Dyadic.hi]
  exact compareLT_sound hz ha

end CFDLean.Exec.E1.Interval
