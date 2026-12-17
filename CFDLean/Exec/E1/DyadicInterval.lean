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

private def checkedReference (i : Dyadic) : Result :=
  if |i.lo| ≤ endpointCap ∧ |i.hi| ≤ endpointCap then .ok i else .error .endpointLimit

private def checked (i : Dyadic) : Result :=
  let cap : ℤ := (1 : ℤ) <<< (1024 + i.precision)
  if |i.lower| ≤ cap ∧ |i.upper| ≤ cap then .ok i else .error .endpointLimit

private theorem endpointBound (p : Nat) (z : ℤ) :
    |z| ≤ (1 : ℤ) <<< (1024 + p) ↔ |(z : ℚ) / scale p| ≤ endpointCap := by
  have cap : ((1 : ℤ) <<< (1024 + p) : ℤ) = ((2 : ℤ) ^ (1024 + p)) := by
    rw [Int.shiftLeft_eq, one_mul]
  rw [cap, abs_div, abs_of_pos (scale_pos p), div_le_iff₀ (scale_pos p)]
  have castShift (k : Nat) : ((1 <<< k : Nat) : ℚ) = (2 : ℚ) ^ k := by
    simp [Nat.shiftLeft_eq, Nat.cast_pow]
  have capRat : endpointCap * scale p = (2 : ℚ) ^ (1024 + p) := by
    rw [pow_add, show endpointCap = (2 : ℚ) ^ 1024 by unfold endpointCap; exact castShift 1024]
    rfl
  rw [capRat]
  exact_mod_cast (Iff.rfl : |z| ≤ (2 : ℤ) ^ (1024 + p) ↔ _)

private theorem checked_eq (i : Dyadic) :
    checked i = checkedReference i := by
  exact if_congr (and_congr (endpointBound i.precision i.lower) (endpointBound i.precision i.upper)) rfl rfl

private theorem checked_sound {i : Dyadic} {v : ℝ} (h : i.Contains v) : Encloses (checked i) v := by
  rw [checked_eq]
  unfold checkedReference
  split <;> simp [Encloses, h]

private def floorRat (p : Nat) (q : ℚ) : ℤ :=
  (q.num <<< p) / (q.den : ℤ)

private theorem floorRat_eq (p : Nat) (q : ℚ) : floorRat p q = ⌊q * scale p⌋ := by
  rw [floorRat, ← Rat.floor_intCast_div_natCast]
  congr 1
  rw [Int.shiftLeft_eq]
  push_cast
  rw [← div_mul_eq_mul_div, Rat.num_div_den]
  rfl

private def ceilRat (p : Nat) (q : ℚ) : ℤ :=
  - (((-q.num) <<< p) / (q.den : ℤ))

private theorem ceilRat_eq (p : Nat) (q : ℚ) : ceilRat p q = ⌈q * scale p⌉ := by
  have eq : ceilRat p q = -floorRat p (-q) := rfl
  rw [eq, floorRat_eq, neg_mul, Int.floor_neg, neg_neg]

private def atGrid (prec : Nat) (n : ℤ) : ℚ := (n : ℚ) / scale prec

private def shiftFloor (p origin : Nat) (n : ℤ) : ℤ :=
  if p ≤ origin then n >>> (origin - p) else n <<< (p - origin)

private theorem shiftFloor_eq (p origin : Nat) (n : ℤ) :
    shiftFloor p origin n = ⌊atGrid origin n * scale p⌋ := by
  unfold atGrid
  by_cases h : p ≤ origin
  · rw [shiftFloor, ite_eq_left h, Int.shiftRight_eq_div_pow, ← Rat.floor_intCast_div_natCast]
    congr 1
    push_cast
    have origin_eq : origin = p + (origin - p) := (Nat.add_sub_of_le h).symm
    unfold scale
    conv_rhs => rw [origin_eq, pow_add]
    field_simp
  · rw [shiftFloor, ite_eq_right h, Int.shiftLeft_eq,
      ← Int.floor_intCast (R := ℚ) (n * (2 : ℤ) ^ (p - origin))]
    congr 1
    push_cast
    have p_eq : p = origin + (p - origin) := (Nat.add_sub_of_le (Nat.le_of_not_ge h)).symm
    unfold scale
    conv_rhs => rw [p_eq, pow_add]
    field_simp

private def packRounded (p : Nat) (lower upper : ℤ) : Result :=
  if h : lower ≤ upper then checked ⟨p, lower, upper, h⟩ else .error .invalidParameters

private def roundReference (p : Nat) (lo hi : ℚ) : Result :=
  let lower := ⌊lo * scale p⌋
  let upper := ⌈hi * scale p⌉
  if h : lower ≤ upper then checkedReference ⟨p, lower, upper, h⟩ else .error .invalidParameters

/-- Outward rounding to grid spacing 2⁻ᵖ. -/
def round (p : Nat) (lo hi : ℚ) : Result :=
  packRounded p (floorRat p lo) (ceilRat p hi)

private theorem round_eq_reference (p : Nat) (lo hi : ℚ) : round p lo hi = roundReference p lo hi := by
  simp only [round, floorRat_eq, ceilRat_eq, packRounded, checked_eq, roundReference]

theorem round_encloses (p : Nat) {lo hi : ℚ} {v : ℝ} (hl : (lo : ℝ) ≤ v) (hh : v ≤ (hi : ℝ)) :
    Encloses (round p lo hi) v := by
  rw [round_eq_reference]
  unfold roundReference
  dsimp only
  split
  · rw [← checked_eq]
    apply checked_sound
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
    rw [checked_eq] at h
    unfold checkedReference at h
    split at h
    · injection h with h
      subst i
      exact ⟨eq, eq⟩
    · contradiction
  · contradiction

private def roundCorners (p : Nat) (ac ad bc bd : ℚ) : Result :=
  round p (min (min ac ad) (min bc bd)) (max (max ac ad) (max bc bd))

private theorem round_atGrid (p : Nat) (lo hi : ℤ) :
    round p (atGrid p lo) (atGrid p hi) = packRounded p lo hi := by
  simp [round, floorRat_eq, ceilRat_eq, atGrid, div_mul_cancel₀ _ (scale_pos p).ne']

private theorem atGrid_add (p : Nat) (a b : ℤ) : atGrid p (a + b) = atGrid p a + atGrid p b := by
  simp [atGrid, add_div]

private theorem atGrid_sub (p : Nat) (a b : ℤ) : atGrid p (a - b) = atGrid p a - atGrid p b := by
  simp [atGrid, sub_div]

def add (p : Nat) (x y : Dyadic) : Result :=
  if x.precision = p ∧ y.precision = p then packRounded p (x.lower + y.lower) (x.upper + y.upper)
  else round p (x.lo + y.lo) (x.hi + y.hi)

private theorem add_eq_round (p : Nat) (x y : Dyadic) :
    add p x y = round p (x.lo + y.lo) (x.hi + y.hi) := by
  unfold add
  split
  next h =>
    rw [← round_atGrid, atGrid_add, atGrid_add]
    simp [Dyadic.lo, Dyadic.hi, atGrid, h.1, h.2]
  · rfl

def sub (p : Nat) (x y : Dyadic) : Result :=
  if x.precision = p ∧ y.precision = p then packRounded p (x.lower - y.upper) (x.upper - y.lower)
  else round p (x.lo - y.hi) (x.hi - y.lo)

private theorem sub_eq_round (p : Nat) (x y : Dyadic) :
    sub p x y = round p (x.lo - y.hi) (x.hi - y.lo) := by
  unfold sub
  split
  next h =>
    rw [← round_atGrid, atGrid_sub, atGrid_sub]
    simp [Dyadic.lo, Dyadic.hi, atGrid, h.1, h.2]
  · rfl

def neg (p : Nat) (x : Dyadic) : Result := round p (-x.hi) (-x.lo)

private theorem atGrid_mul (p q : Nat) (x y : ℤ) :
    atGrid p x * atGrid q y = atGrid (p + q) (x * y) := by
  simp [atGrid, scale, pow_add, Int.cast_mul, div_mul_div_comm]

private theorem atGrid_monotone (p : Nat) : Monotone (atGrid p) := fun _ _ h =>
  div_le_div_of_nonneg_right (by exact_mod_cast h) (scale_pos p).le

private def shiftCeil (p origin : Nat) (n : ℤ) : ℤ :=
  -shiftFloor p origin (-n)

private theorem shiftCeil_eq (p origin : Nat) (n : ℤ) :
    shiftCeil p origin n = ⌈atGrid origin n * scale p⌉ := by
  simp only [shiftCeil, shiftFloor_eq, atGrid, Int.cast_neg, neg_div, neg_mul, Int.floor_neg, neg_neg]

/-- Products have a common power-of-two denominator, so their integer numerators
can be ordered before shifting the selected endpoints outwards. -/
def mul (p : Nat) (x y : Dyadic) : Result :=
  let ac := x.lower * y.lower
  let ad := x.lower * y.upper
  let bc := x.upper * y.lower
  let bd := x.upper * y.upper
  let origin := x.precision + y.precision
  packRounded p (shiftFloor p origin (min (min ac ad) (min bc bd)))
    (shiftCeil p origin (max (max ac ad) (max bc bd)))

private theorem mul_eq_roundCorners (p : Nat) (x y : Dyadic) :
    mul p x y = roundCorners p (x.lo*y.lo) (x.lo*y.hi) (x.hi*y.lo) (x.hi*y.hi) := by
  have products (a b : ℤ) : (a : ℚ) / scale x.precision * ((b : ℚ) / scale y.precision) =
      atGrid (x.precision + y.precision) (a * b) := atGrid_mul x.precision y.precision a b
  simp only [mul, roundCorners, round, Dyadic.lo, Dyadic.hi, products,
    shiftFloor_eq, shiftCeil_eq, floorRat_eq, ceilRat_eq,
    (atGrid_monotone _).map_min, (atGrid_monotone _).map_max]

private def divReference (p : Nat) (x y : Dyadic) : Result :=
  if y.hi < 0 ∨ 0 < y.lo then roundCorners p (x.lo/y.lo) (x.lo/y.hi) (x.hi/y.lo) (x.hi/y.hi)
  else .error .undefinedDivision

private theorem div_antitone_nonpos {a c d : ℚ} (ha : a ≤ 0) (hc : 0 < c) (hcd : c ≤ d) :
    a / c ≤ a / d := by
  have h := div_le_div_of_nonneg_left (neg_nonneg.mpr ha) hc hcd
  exact neg_le_neg_iff.mp (by simpa only [neg_div] using h)

private theorem lower_corner (a b c d : ℚ) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    min (min (a / c) (a / d)) (min (b / c) (b / d)) = a / (if 0 ≤ a then d else c) := by
  rw [min_eq_left (min_le_min (div_le_div_of_nonneg_right hab hc.le)
      (div_le_div_of_nonneg_right hab (hc.le.trans hcd)))]
  split
  next h => exact min_eq_right (div_le_div_of_nonneg_left h hc hcd)
  next h => exact min_eq_left (div_antitone_nonpos (le_of_not_ge h) hc hcd)

private theorem upper_corner (a b c d : ℚ) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    max (max (a / c) (a / d)) (max (b / c) (b / d)) = b / (if 0 ≤ b then c else d) := by
  rw [max_eq_right (max_le_max (div_le_div_of_nonneg_right hab hc.le)
      (div_le_div_of_nonneg_right hab (hc.le.trans hcd)))]
  split
  next h => exact max_eq_left (div_le_div_of_nonneg_left h hc hcd)
  next h => exact max_eq_right (div_antitone_nonpos (le_of_not_ge h) hc hcd)

private def shiftNum (p origin : Nat) (a : ℤ) := a <<< (p - origin)
private def shiftDen (p origin : Nat) (b : ℕ) := b <<< (origin - p)

private theorem shift_quotient (p q : Nat) (a : ℤ) (b : ℕ) (hb : 0 < b) :
    (shiftNum p q a : ℚ) / (shiftDen p q b : ℚ) = (a : ℚ) / b * scale p / scale q := by
  rcases le_total p q with h | h
  · have eq : q = p + (q - p) := (Nat.add_sub_of_le h).symm
    unfold shiftNum shiftDen scale
    rw [Int.shiftLeft_eq, Nat.shiftLeft_eq, Nat.sub_eq_zero_of_le h, pow_zero, mul_one]
    push_cast
    conv_rhs => rw [eq, pow_add]
    field_simp
  · have eq : p = q + (p - q) := (Nat.add_sub_of_le h).symm
    unfold shiftNum shiftDen scale
    rw [Int.shiftLeft_eq, Nat.shiftLeft_eq, Nat.sub_eq_zero_of_le h, pow_zero, mul_one]
    push_cast
    conv_rhs => rw [eq, pow_add]
    field_simp

private theorem atGrid_nonneg (p : Nat) (a : ℤ) : 0 ≤ atGrid p a ↔ 0 ≤ a := by
  unfold atGrid
  rw [le_div_iff₀ (scale_pos p), zero_mul]
  norm_cast

private theorem atGrid_pos (p : Nat) (a : ℤ) : 0 < atGrid p a ↔ 0 < a := by
  unfold atGrid
  rw [lt_div_iff₀ (scale_pos p), zero_mul]
  norm_cast

private theorem atGrid_neg (p : Nat) (a : ℤ) : atGrid p (-a) = -atGrid p a := by
  simp [atGrid, neg_div]

private theorem div_shift_quotient (p x y : Nat) (a b : ℤ) (hb : 0 < b) :
    (shiftNum (p + y) x a : ℚ) / (shiftDen (p + y) x b.toNat : ℚ) =
      atGrid x a / atGrid y b * scale p := by
  have bpos : 0 < b.toNat := by omega
  rw [shift_quotient (b := b.toNat) _ _ _ bpos]
  have bcast : (b.toNat : ℚ) = (b : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hb.le
  rw [bcast]
  unfold atGrid scale
  rw [pow_add]
  have bne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp

private def divGridFloor (p x y : Nat) (a b : ℤ) : ℤ :=
  shiftNum (p + y) x a / (shiftDen (p + y) x b.toNat : ℤ)

private def divGridCeil (p x y : Nat) (a b : ℤ) : ℤ :=
  -divGridFloor p x y (-a) b

private theorem divGridFloor_eq (p x y : Nat) (a b : ℤ) (hb : 0 < b) :
    divGridFloor p x y a b = ⌊atGrid x a / atGrid y b * scale p⌋ := by
  rw [divGridFloor, ← Rat.floor_intCast_div_natCast, div_shift_quotient _ _ _ _ _ hb]

private theorem divGridCeil_eq (p x y : Nat) (a b : ℤ) (hb : 0 < b) :
    divGridCeil p x y a b = ⌈atGrid x a / atGrid y b * scale p⌉ := by
  rw [divGridCeil, divGridFloor_eq _ _ _ _ _ hb, atGrid_neg, neg_div, neg_mul, Int.floor_neg, neg_neg]

private def divBoundsPositive (p x y : Nat) (a b c d : ℤ) : ℤ × ℤ :=
  (divGridFloor p x y a (if 0 ≤ a then d else c), divGridCeil p x y b (if 0 ≤ b then c else d))

private def rationalCorners (p : Nat) (a b c d : ℚ) : ℤ × ℤ :=
  (⌊min (min (a / c) (a / d)) (min (b / c) (b / d)) * scale p⌋,
   ⌈max (max (a / c) (a / d)) (max (b / c) (b / d)) * scale p⌉)

private theorem divBoundsPositive_eq (p x y : Nat) {a b c d : ℤ} (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    divBoundsPositive p x y a b c d = rationalCorners p (atGrid x a) (atGrid x b) (atGrid y c) (atGrid y d) := by
  have hd := hc.trans_le hcd
  unfold divBoundsPositive rationalCorners
  rw [lower_corner _ _ _ _ (atGrid_monotone x hab) ((atGrid_pos y c).2 hc) (atGrid_monotone y hcd),
    upper_corner _ _ _ _ (atGrid_monotone x hab) ((atGrid_pos y c).2 hc) (atGrid_monotone y hcd),
    divGridFloor_eq _ _ _ _ _ (by split <;> assumption), divGridCeil_eq _ _ _ _ _ (by split <;> assumption)]
  simp only [atGrid_nonneg]
  congr 2 <;> split <;> simp_all

private theorem rationalCorners_neg (p : Nat) (a b c d : ℚ) :
    rationalCorners p (-b) (-a) (-d) (-c) = rationalCorners p a b c d := by
  simp [rationalCorners, min_comm, min_left_comm, max_comm, max_left_comm]

private theorem atGrid_lt_zero (p : Nat) (a : ℤ) : atGrid p a < 0 ↔ a < 0 := by
  unfold atGrid
  rw [div_lt_iff₀ (scale_pos p), zero_mul]
  norm_cast

private theorem pack_rationalCorners (p : Nat) (a b c d : ℚ) :
    packRounded p (rationalCorners p a b c d).1 (rationalCorners p a b c d).2 =
      roundCorners p (a / c) (a / d) (b / c) (b / d) := by
  simp only [rationalCorners, roundCorners, round, floorRat_eq, ceilRat_eq]

private def divFast (p : Nat) (x y : Dyadic) : Result :=
  if 0 < y.lower then
    let bounds := divBoundsPositive p x.precision y.precision x.lower x.upper y.lower y.upper
    packRounded p bounds.1 bounds.2
  else if y.upper < 0 then
    let bounds := divBoundsPositive p x.precision y.precision (-x.upper) (-x.lower) (-y.upper) (-y.lower)
    packRounded p bounds.1 bounds.2
  else .error .undefinedDivision

private theorem divFast_eq (p : Nat) (x y : Dyadic) : divFast p x y = divReference p x y := by
  have yorder := y.ordered
  have xorder := x.ordered
  have yl : 0 < y.lo ↔ 0 < y.lower := atGrid_pos _ _
  have yh : y.hi < 0 ↔ y.upper < 0 := atGrid_lt_zero _ _
  unfold divFast divReference
  simp only [yl, yh]
  by_cases hp : 0 < y.lower
  · simp only [ite_eq_left hp, ite_eq_left (Or.inr hp)]
    rw [divBoundsPositive_eq _ _ _ xorder hp yorder, pack_rationalCorners]
    rfl
  · rw [ite_eq_right hp]
    by_cases hn : y.upper < 0
    · simp only [ite_eq_left hn, ite_eq_left (Or.inl hn)]
      have hx : -x.upper ≤ -x.lower := by omega
      have hy : 0 < -y.upper := by omega
      have hxy : -y.upper ≤ -y.lower := by omega
      rw [divBoundsPositive_eq _ _ _ hx hy hxy]
      simp only [atGrid_neg, rationalCorners_neg, pack_rationalCorners]
      rfl
    · simp [hn, hp]

/-- Divide using the extreme corners and exactly rounded integer quotients. -/
def div (p : Nat) (x y : Dyadic) : Result := divFast p x y

private theorem div_eq_reference (p : Nat) (x y : Dyadic) : div p x y = divReference p x y :=
  divFast_eq p x y


def absolute (p : Nat) (x : Dyadic) : Result :=
  round p (if x.lo ≤ 0 ∧ 0 ≤ x.hi then 0 else min |x.lo| |x.hi|) (max |x.lo| |x.hi|)

def maximum (p : Nat) (x y : Dyadic) : Result := round p (max x.lo y.lo) (max x.hi y.hi)

theorem add_encloses (p : Nat) {x y : Dyadic} {a b : ℝ} (ha : x.Contains a) (hb : y.Contains b) :
    Encloses (add p x y) (a + b) := by
  rw [add_eq_round]
  apply round_encloses <;> simp only [Rat.cast_add]
  exacts [add_le_add ha.1 hb.1, add_le_add ha.2 hb.2]

theorem sub_encloses (p : Nat) {x y : Dyadic} {a b : ℝ} (ha : x.Contains a) (hb : y.Contains b) :
    Encloses (sub p x y) (a - b) := by
  rw [sub_eq_round]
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
  rw [mul_eq_roundCorners]
  apply round_encloses <;> simp only [Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  exacts [h.1, h.2]

theorem divisor_ne_zero {y : Dyadic} {b : ℝ} (hb : y.Contains b) (h : y.hi < 0 ∨ 0 < y.lo) : b ≠ 0 := by
  rcases h with h | h
  · exact ne_of_lt (hb.2.trans_lt (by exact_mod_cast h))
  · exact ne_of_gt ((show 0 < (y.lo : ℝ) by exact_mod_cast h).trans_le hb.1)

theorem div_encloses (p : Nat) {x y : Dyadic} {a b : ℝ} (ha : x.Contains a) (hb : y.Contains b) :
    Encloses (div p x y) (a/b) := by
  rw [div_eq_reference]
  unfold divReference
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
