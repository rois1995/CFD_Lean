import CFDLean.Exec.LimiterRefinement
import CFDLean.Exec.FV.HighOrderSamples
import CFDLean.Exec.FV.Contracts.Blocks.HO.Local

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Blocks

open HighOrderSamples
open scoped BigOperators

/-- An endpoint pair need not integrate to the mean. The actual midpoint restores it. -/
theorem lobatto_mean (m l r : ℝ) :
    l / 6 + (2 / 3) * lobattoMiddle m l r + r / 6 = m := by
  unfold lobattoMiddle
  ring

/-- Nodes appear in the same order as in the Cartesian driver. -/
def gaussLegendre3 : CartesianWeno.Quadrature ℝ :=
  let a := Real.sqrt (3 / 5) / 2
  #v[(-a, 5 / 18), (0, 4 / 9), (a, 5 / 18)]

/-- The shared evaluator preserves the central mean under three-node quadrature. -/
theorem transverse_quadrature_mean (m : ℝ) (p : CartesianWeno.Polynomial ℝ) :
    (∑ j : Fin 3, (gaussLegendre3[j]).2 *
      CartesianWeno.evaluate m p (gaussLegendre3[j]).1) = m := by
  have square : (Real.sqrt (3 / 5 : ℝ) / 2) ^ 2 = 3 / 20 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 5)]
    norm_num
  rw [Fin.sum_univ_three]
  change (5 / 18 : ℝ) * CartesianWeno.evaluate m p (-(Real.sqrt (3 / 5) / 2)) +
    (4 / 9) * CartesianWeno.evaluate m p 0 +
    (5 / 18) * CartesianWeno.evaluate m p (Real.sqrt (3 / 5) / 2) = m
  generalize ha : Real.sqrt (3 / 5 : ℝ) / 2 = a at square ⊢
  change (5 / 18 : ℝ) *
      (m + (p[0] * -a + p[1] * ((-a) * (-a) - 1 / 12) +
        p[2] * ((-a) * (-a)) * (-a) + p[3] * (((-a) * (-a)) * ((-a) * (-a)) - 1 / 80))) +
    (4 / 9) * (m + (p[0] * 0 + p[1] * (0 * 0 - 1 / 12) + p[2] * (0 * 0) * 0 +
      p[3] * ((0 * 0) * (0 * 0) - 1 / 80))) +
    (5 / 18) * (m + (p[0] * a + p[1] * (a * a - 1 / 12) +
      p[2] * (a * a) * a + p[3] * ((a * a) * (a * a) - 1 / 80))) = m
  have aa : a * a = 3 / 20 := by simpa [pow_two] using square
  rw [neg_mul_neg, aa]
  ring

/-- The means provided by the actual transverse evaluator recover each conserved component. -/
theorem transverse_lineMeans_mean {S : Type} {n : ℕ} (coordinates : Components ℝ S)
    (epsilon : ℝ) (u : Mesh2D.Values S (n * n)) (normalX : Bool) (cell : Fin (n * n))
    (k : Fin coordinates.count)
    (roundTrip : ∀ values, coordinates.unpack (coordinates.pack values) k = values k) :
    let lines := CartesianWeno.lineMeans coordinates epsilon gaussLegendre3 u normalX cell
    (∑ q : Fin 3, (gaussLegendre3[q]).2 * coordinates.unpack lines[q] k) =
      coordinates.unpack u[cell] k := by
  simp only [CartesianWeno.lineMeans_component coordinates epsilon gaussLegendre3 u normalX cell _ k roundTrip]
  exact transverse_quadrature_mean _ _

/-- At each transverse node the actual endpoints and the added midpoint recover its line mean. -/
theorem cartesian_lobatto_mean {S : Type} {n : ℕ} (coordinates : Components ℝ S)
    (epsilon : ℝ) (u : Mesh2D.Values S (n * n)) (cell : Fin (n * n))
    (left right : Bool → Fin 3 → S) (k : Fin coordinates.count)
    (roundTrip : ∀ values, coordinates.unpack (coordinates.pack values) k = values k) :
    let line (normalX : Bool) (q : Fin 3) :=
      coordinates.unpack (CartesianWeno.lineMeans coordinates epsilon gaussLegendre3 u normalX cell)[q] k
    (∑ d : Bool, ∑ q : Fin 3, ((gaussLegendre3[q]).2 / 2) *
      (coordinates.unpack (left d q) k / 6 +
        (2 / 3) * lobattoMiddle (line d q) (coordinates.unpack (left d q) k)
          (coordinates.unpack (right d q) k) + coordinates.unpack (right d q) k / 6)) =
      coordinates.unpack u[cell] k := by
  have line (d : Bool) := transverse_lineMeans_mean coordinates epsilon u d cell k roundTrip
  dsimp only
  simp only [lobatto_mean]
  simp only [Fintype.sum_bool, div_mul_eq_mul_div, ← Finset.sum_div, line]
  ring


/-- The executable clamp is redundant when the mean is inside the prescribed interval. -/
theorem scaleFactor_eq_min (lo hi m low high : ℝ) (hl : lo ≤ m) (hh : m ≤ hi) :
    scaleFactor lo hi m low high =
      min 1 (min (if hi < high then (hi - m) / (high - m) else 1)
        (if low < lo then (m - lo) / (m - low) else 1)) := by
  have minReal (a b : ℝ) : Scalar.min a b = min a b := by
    change -max (-a) (-b) = min a b
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
  simp only [scaleFactor, minReal]
  change max 0 (min 1 (min _ _)) = _
  apply max_eq_right
  apply le_min (by norm_num)
  apply le_min
  · split_ifs with h
    · exact div_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (hh.trans h.le))
    · norm_num
  · split_ifs with h
    · exact div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (h.le.trans hl))
    · norm_num

/-- Every sample between the evaluated extrema is admissible after scaling. -/
theorem scaled_sample_mem (lo hi m low high x : ℝ) (hl : lo ≤ m) (hh : m ≤ hi)
    (hmin : low ≤ x) (hmax : x ≤ high) :
    scaleSample m (scaleFactor lo hi m low high) x ∈ Set.Icc lo hi := by
  let θ := scaleFactor lo hi m low high
  let up : ℝ := if hi < high then (hi - m) / (high - m) else 1
  let down : ℝ := if low < lo then (m - lo) / (m - low) else 1
  have eq : θ = min 1 (min up down) := scaleFactor_eq_min lo hi m low high hl hh
  have θ0 : 0 ≤ θ := le_max_left _ _
  have θ1 : θ ≤ 1 := eq ▸ min_le_left 1 (min up down)
  have upBound : θ ≤ up := eq ▸ (min_le_right 1 (min up down)).trans (min_le_left up down)
  have downBound : θ ≤ down := eq ▸ (min_le_right 1 (min up down)).trans (min_le_right up down)
  change lo ≤ m + θ * (x - m) ∧ m + θ * (x - m) ≤ hi
  constructor
  · by_cases hx : m ≤ x
    · linarith [mul_nonneg θ0 (sub_nonneg.mpr hx)]
    · by_cases bad : low < lo
      · have den : 0 < m - low := sub_pos.mpr (bad.trans_le hl)
        have h := (le_div_iff₀ den).mp (by simpa [down, bad] using downBound)
        have g := mul_le_mul_of_nonneg_left (sub_le_sub_left hmin m) θ0
        linarith [h, g, show θ * (x - m) = -(θ * (m - x)) by ring]
      · have lx : lo ≤ x := (le_of_not_gt bad).trans hmin
        have g := mul_le_mul_of_nonneg_right θ1 (sub_nonneg.mpr (le_of_not_ge hx))
        linarith [lx, g, show θ * (x - m) = -(θ * (m - x)) by ring]
  · by_cases hx : x ≤ m
    · linarith [mul_nonpos_of_nonneg_of_nonpos θ0 (sub_nonpos.mpr hx)]
    · by_cases bad : hi < high
      · have den : 0 < high - m := sub_pos.mpr (hh.trans_lt bad)
        have h := (le_div_iff₀ den).mp (by simpa [up, bad] using upBound)
        have g := mul_le_mul_of_nonneg_left (sub_le_sub_right hmax m) θ0
        linarith
      · have xh : x ≤ hi := hmax.trans (le_of_not_gt bad)
        have g := mul_le_mul_of_nonneg_right θ1 (sub_nonneg.mpr (le_of_not_ge hx))
        linarith

/-- The diagnostic polynomial reproduces the selected pair and its derived interior value. -/
theorem lobattoPolynomial_samples (mean left right : ℝ) :
    let polynomial := lobattoPolynomial mean left right
    CartesianWeno.evaluate mean polynomial (-1 / 2) = left ∧
      CartesianWeno.evaluate mean polynomial 0 = lobattoMiddle mean left right ∧
      CartesianWeno.evaluate mean polynomial (1 / 2) = right := by
  dsimp only
  constructor
  · norm_num [CartesianWeno.evaluate, CartesianWeno.square, lobattoPolynomial]
    ring
  constructor
  · norm_num [CartesianWeno.evaluate, CartesianWeno.square, lobattoPolynomial, lobattoMiddle]
    ring
  · norm_num [CartesianWeno.evaluate, CartesianWeno.square, lobattoPolynomial]
    ring

/-- A mean-reproducing MUSCL pair gives the affine specialization of the same polynomial. -/
theorem lobattoPolynomial_of_midpoint (mean left right : ℝ)
    (h : (left + right) / 2 = mean) (x : ℝ) :
    CartesianWeno.evaluate mean (lobattoPolynomial mean left right) x =
      mean + (right - left) * x := by
  have curvature : left + right - 2 * mean = 0 := by linarith
  simp [CartesianWeno.evaluate, lobattoPolynomial, curvature]

/-- With the mean fixed, the endpoint evidence determines both quadratic coefficients. -/
theorem lobattoPolynomial_coefficients (mean left right : ℝ)
    (p : CartesianWeno.Polynomial ℝ) (cubic : p[2] = 0) (quartic : p[3] = 0)
    (hl : CartesianWeno.evaluate mean p (-1 / 2) = left)
    (hr : CartesianWeno.evaluate mean p (1 / 2) = right) :
    p[0] = right - left ∧ p[1] = 3 * (left + right - 2 * mean) := by
  simp [CartesianWeno.evaluate, CartesianWeno.square, cubic, quartic] at hl hr
  constructor <;> linarith

/-- Applying the same factor to every sample preserves the conservative mean. -/
theorem scaled_samples_mean {I : Type} [Fintype I] (w x : I → ℝ) (m θ : ℝ)
    (total : (∑ i, w i) = 1) (mean : (∑ i, w i * x i) = m) :
    (∑ i, w i * scaleSample m θ (x i)) = m := by
  simpa only [scaleSample, smul_eq_mul] using
    (radial_sample_mean w x m θ total (by simpa only [smul_eq_mul] using mean))

end CFDLean.Exec.FV.Contracts.Blocks

end
