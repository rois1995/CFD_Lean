import CFDLean.Entropy.Scalar.SSP

/-! Conservative exact-field criterion for the entropy change of one periodic FE action. -/

namespace CFDLean.Scalar.FiniteVolume

open Periodic
open scoped BigOperators

variable {I K : Type*}

def fluxDivergence [Sub K] (g : Grid I) (face : I → K) (i : I) : K :=
  face i - face (g.prev i)

def dissipationAt [Sub K] [Mul K] (g : Grid I) (u face : I → K) (i : I) : K :=
  (u i - u (g.next i)) * face i

def divergenceSquareAt [Sub K] [Mul K] (g : Grid I) (face : I → K) (i : I) : K :=
  let difference := fluxDivergence g face i
  difference * difference

variable [Fintype I] [Field K]

def dissipationMargin (g : Grid I) (u face : I → K) : K :=
  ∑ i, dissipationAt g u face i

def divergenceSquares (g : Grid I) (face : I → K) : K :=
  ∑ i, divergenceSquareAt g face i

def conservativeUpdate (g : Grid I) (ratio : K) (u face : I → K) (i : I) : K :=
  u i - ratio * fluxDivergence g face i

def weightedEntropy (dx : K) (u : I → K) : K := dx * ∑ i, quadraticEntropy (u i)

def weightedMass (dx : K) (u : I → K) : K := dx * ∑ i, u i

private theorem divergence_sum (g : Grid I) (face : I → K) :
    ∑ i, fluxDivergence g face i = 0 := by
  have shift : (∑ i, face (g.prev i)) = ∑ i, face i :=
    Fintype.sum_equiv g.next.symm _ _ fun _ => rfl
  simp only [fluxDivergence, Finset.sum_sub_distrib, shift, sub_self]

private theorem work_sum (g : Grid I) (u face : I → K) :
    (∑ i, u i * fluxDivergence g face i) = dissipationMargin g u face := by
  have shift : (∑ i, u i * face (g.prev i)) = ∑ i, u (g.next i) * face i := by
    refine Fintype.sum_equiv g.next.symm _ _ ?_
    intro i
    change u i * face (g.prev i) = u (g.next (g.prev i)) * face (g.prev i)
    rw [g.next_prev]
  simp only [fluxDivergence, dissipationMargin, dissipationAt, mul_sub, sub_mul, Finset.sum_sub_distrib, shift]

theorem conservativeUpdate_mass (g : Grid I) (dx ratio : K) (u face : I → K) :
    weightedMass dx (conservativeUpdate g ratio u face) = weightedMass dx u := by
  simp only [weightedMass, conservativeUpdate, Finset.sum_sub_distrib, ← Finset.mul_sum,
    divergence_sum, mul_zero, sub_zero]

theorem conservativeUpdate_entropyChange [CharZero K] (g : Grid I) (dx ratio : K) (u face : I → K) :
    weightedEntropy dx (conservativeUpdate g ratio u face) - weightedEntropy dx u =
      dx * (-ratio * dissipationMargin g u face + ratio^2 * divergenceSquares g face / 2) := by
  have cell (i : I) : quadraticEntropy (conservativeUpdate g ratio u face i) - quadraticEntropy (u i) =
      -ratio * (u i * fluxDivergence g face i) + (ratio^2 / 2) * fluxDivergence g face i ^ 2 := by
    unfold quadraticEntropy conservativeUpdate
    ring
  unfold weightedEntropy
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp only [cell, Finset.sum_add_distrib, ← Finset.mul_sum, work_sum, divergenceSquares, divergenceSquareAt, sq]
  ring

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem candidate_entropy (g : Grid I) (dx ratio : K) (u face : I → K)
    (hdx : 0 < dx) (hratio : 0 ≤ ratio)
    (quadratic : ratio * divergenceSquares g face ≤ 2 * dissipationMargin g u face) :
    weightedEntropy dx (conservativeUpdate g ratio u face) ≤ weightedEntropy dx u := by
  have h := mul_le_mul_of_nonneg_left quadratic hratio
  have changeNonpos : -ratio * dissipationMargin g u face + ratio^2 * divergenceSquares g face / 2 ≤ 0 := by
    nlinarith only [h]
  have change := conservativeUpdate_entropyChange g dx ratio u face
  rw [← sub_nonpos, change]
  exact mul_nonpos_of_nonneg_of_nonpos hdx.le changeNonpos

end CFDLean.Scalar.FiniteVolume
