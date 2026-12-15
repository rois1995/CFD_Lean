import CFDLean.Exec.FV.Contracts.Multidimensional.EulerContactEntropy
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerSSPEntropy
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerLineChecker

/-! Local entropy and conservation on the actual first-order periodic Euler line. -/

noncomputable section

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.FV1D CFDLean.Exec.FV1D.Compatibility
open scoped BigOperators

def eulerLineDomain (g : ℝ) : Set (EulerState ℝ) :=
  {u | 0 < u 0 ∧ 0 < pressure 1 2 g u}

def eulerLineEntropy (g : ℝ) (u : EulerState ℝ) : ℝ :=
  -(u 0) * (Real.log (pressure 1 2 g u) - g * Real.log (u 0))

def eulerLinePhysical (g : ℝ) : EulerState ℝ → EulerState ℝ :=
  (euler 1 2 g abs Real.sqrt max).flux

def eulerLineEntropyFlux (g : ℝ) (u : EulerState ℝ) : ℝ :=
  eulerLineEntropy g u * (u 1 / u 0)

def eulerLineSpeed (g : ℝ) : EulerState ℝ → EulerState ℝ → ℝ :=
  (euler 1 2 g abs Real.sqrt max).speed

theorem eulerLineSpeed_symm (g : ℝ) (l r : EulerState ℝ) :
    eulerLineSpeed g l r = eulerLineSpeed g r l := by
  exact max_comm _ _

theorem eulerLineSpeed_pos {g : ℝ} (hg : 1 < g) {l r : EulerState ℝ} (hl : l ∈ eulerLineDomain g) :
    0 < eulerLineSpeed g l r := by
  exact (add_pos_of_nonneg_of_pos (abs_nonneg _)
    (Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) hl.2) hl.1))).trans_le (le_max_left _ _)

theorem eulerLine_rusanov (g : ℝ) (l r : EulerState ℝ) :
    eulerLineTransfer g Real.sqrt l r = rusanovTransfer (eulerLinePhysical g) (eulerLineSpeed g l r) l r := by
  funext k
  change 1 / 2 * (eulerLinePhysical g l k + eulerLinePhysical g r k) -
    eulerLineSpeed g l r * (1 / 2) * (r k - l k) =
    1 / 2 * (eulerLinePhysical g l k + eulerLinePhysical g r k) -
    eulerLineSpeed g l r / 2 * (r k - l k)
  ring

def eulerLineIncidences (g : ℝ) (u : Array (EulerState ℝ)) (i : Fin u.size) : EulerCellFaces Bool 3 where
  length := fun _ => 1
  rate := fun right => eulerLineSpeed g u[i] (if right then u[nextIdx i] else u[prevIdx i])
  neighbor := fun right => if right then u[nextIdx i] else u[prevIdx i]
  physical := fun right q => if right then eulerLinePhysical g q else -eulerLinePhysical g q
  normalFlux := fun right q => if right then eulerLineEntropyFlux g q else -eulerLineEntropyFlux g q

theorem eulerLineIncidences_closure (g : ℝ) (u : Array (EulerState ℝ)) (i : Fin u.size) :
    (∑ e, (eulerLineIncidences g u i).length e • (eulerLineIncidences g u i).physical e u[i]) = 0 ∧
    (∑ e, (eulerLineIncidences g u i).length e * (eulerLineIncidences g u i).normalFlux e u[i]) = 0 := by
  simp [eulerLineIncidences]

theorem eulerLineForward_firstOrder_size (dx g dt : ℝ) (u : Array (EulerState ℝ)) :
    (realEulerLineForward .firstOrder dx g 0 dt u).size = u.size := by
  unfold realEulerLineForward
  rw [← eulerLineFromPairs_eq_profile]
  simp only [eulerLineFromPairs_size]

def eulerLineNext (dx g dt : ℝ) (u : Array (EulerState ℝ)) (i : Fin u.size) : EulerState ℝ :=
  (realEulerLineForward .firstOrder dx g 0 dt u)[i.val]'(by simpa only [eulerLineForward_firstOrder_size] using i.isLt)

private theorem eulerLineFirstOrder_cell (dx g dt : ℝ) (u : Array (EulerState ℝ)) (i : Fin u.size) (k : Fin 3) :
    eulerLineNext dx g dt u i k = u[i] k - (dt/dx) *
      (eulerLineTransfer g Real.sqrt u[i] u[nextIdx i] k - eulerLineTransfer g Real.sqrt u[prevIdx i] u[i] k) := by
  let pair := eulerLineSelect (realEulerValid g) u (eulerLineRawPairs .firstOrder dx 0 u)
  have terms (i : Fin u.size) : pair.get i = (u[i], u[i]) :=
    congrFun (eulerLineSelect_profile .firstOrder dx 0 (realEulerValid g) u) i
  have observed : eulerLineFromPairs .firstOrder dx g Real.sqrt dt u pair =
      realEulerLineForward .firstOrder dx g 0 dt u :=
    eulerLineFromPairs_eq_profile .firstOrder dx g 0 Real.sqrt (realEulerValid g) dt u
  have h := congrArg (fun (v : Array (EulerState ℝ)) => v[i.val]?) observed
  rw [Array.getElem?_eq_getElem (by simp), Array.getElem?_eq_getElem
    (by simpa only [eulerLineForward_firstOrder_size] using i.isLt)] at h
  have cell := eulerLineFromPairs_cell .firstOrder dx g Real.sqrt dt u pair i k
  rw [congrFun (Option.some.inj h) k, terms, terms, terms] at cell
  exact cell

theorem eulerLineFirstOrder_eq_incidentAdvance (dx g dt : ℝ) (u : Array (EulerState ℝ)) (i : Fin u.size) :
    eulerLineNext dx g dt u i = (eulerLineIncidences g u i).advance (dt/dx) u[i] := by
  funext k
  rw [eulerLineFirstOrder_cell, eulerLine_rusanov, eulerLine_rusanov]
  simp only [EulerCellFaces.advance, Fintype.sum_bool, eulerLineIncidences, one_smul,
    ite_true, Bool.false_eq_true, ite_false, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  rw [eulerLineSpeed_symm g u[i] u[prevIdx i]]
  simp only [rusanovTransfer, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  ring

def eulerLineFaceEntropy (g : ℝ) (l r : EulerState ℝ) : Prop :=
  RusanovFaceEntropy (eulerLineDomain g) (eulerLineEntropy g) (eulerLinePhysical g) (eulerLineEntropyFlux g)
    (eulerLineSpeed g l r) l r

def eulerLineQ (g : ℝ) (l r : EulerState ℝ) : ℝ :=
  rusanovEntropyFlux (eulerLineEntropy g) (eulerLineEntropyFlux g) (eulerLineSpeed g l r) l r

theorem eulerLineFirstOrder_localEntropy {g dx dt : ℝ} (hg : 1 < g) (hx : 0 < dx) (ht : 0 ≤ dt)
    (u : Array (EulerState ℝ)) (i : Fin u.size) (mean : u[i] ∈ eulerLineDomain g)
    (forward : eulerLineFaceEntropy g u[i] u[nextIdx i])
    (backward : eulerLineFaceEntropy g u[prevIdx i] u[i])
    (cfl : (dt/dx) * (eulerLineSpeed g u[prevIdx i] u[i] + eulerLineSpeed g u[i] u[nextIdx i]) ≤ 1) :
    eulerLineNext dx g dt u i ∈ eulerLineDomain g ∧
    eulerLineEntropy g (eulerLineNext dx g dt u i) ≤
      eulerLineEntropy g u[i] - (dt/dx) * (eulerLineQ g u[i] u[nextIdx i] - eulerLineQ g u[prevIdx i] u[i]) := by
  rw [eulerLineFirstOrder_eq_incidentAdvance]
  have convex : ConvexOn ℝ (eulerLineDomain g) (eulerLineEntropy g) := physicalEulerLineEntropy_convex hg
  have rate : ∀ side, 0 < (eulerLineIncidences g u i).rate side := fun side =>
    eulerLineSpeed_pos hg mean
  have localCFL : ∑ e, (eulerLineIncidences g u i).weight (dt/dx) e ≤ 1 := by
    simp only [Fintype.sum_bool, EulerCellFaces.weight, eulerLineIncidences, mul_one, ite_true,
      Bool.false_eq_true, ite_false, eulerLineSpeed_symm g u[i] u[prevIdx i]]
    linarith only [cfl]
  have guards (b : Bool) :
      RusanovFaceEntropy (eulerLineDomain g) (eulerLineEntropy g) ((eulerLineIncidences g u i).physical b)
        ((eulerLineIncidences g u i).normalFlux b) ((eulerLineIncidences g u i).rate b)
        u[i] ((eulerLineIncidences g u i).neighbor b) := by
    cases b
    · simpa only [eulerLineIncidences, Bool.false_eq_true, ite_false, eulerLineSpeed_symm g u[i] u[prevIdx i]]
        using rusanovFaceEntropy_reverse backward
    · exact forward
  have closure := eulerLineIncidences_closure g u i
  have h := (eulerLineIncidences g u i).advance_entropy (dt/dx) u[i] convex mean (div_nonneg ht hx.le)
    (fun _ => zero_le_one) rate localCFL closure.1 closure.2 guards
  refine ⟨h.1, h.2.trans_eq ?_⟩
  simp only [Fintype.sum_bool, eulerLineIncidences, one_mul, Bool.false_eq_true, ite_false,
    ite_true, eulerLineSpeed_symm g u[i] u[prevIdx i], rusanovEntropyFlux_reverse, eulerLineQ]
  ring

private theorem sum_prevIdx {n : Nat} (q : Fin n → ℝ) :
    ∑ i, q (prevIdx i) = ∑ i, q i := by
  let prev : Fin n ≃ Fin n := ⟨prevIdx, nextIdx, nextOfPrevious, CFDLean.Exec.prevIdx_nextIdx⟩
  exact Equiv.sum_comp prev q

theorem eulerLineFirstOrder_conserved (dx g dt : ℝ) (u : Array (EulerState ℝ)) (k : Fin 3) :
    ∑ i : Fin u.size, dx * eulerLineNext dx g dt u i k = ∑ i : Fin u.size, dx * u[i] k := by
  let transfer (i : Fin u.size) := eulerLineTransfer g Real.sqrt u[i] u[nextIdx i] k
  have cell (i : Fin u.size) : eulerLineNext dx g dt u i k =
      u[i] k - (dt/dx) * (transfer i - transfer (prevIdx i)) := by
    rw [eulerLineFirstOrder_cell]
    simp only [transfer, nextOfPrevious]
  simp only [cell, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_prevIdx, sub_self, sub_zero]

theorem eulerLineFirstOrder_globalEntropy {g dx dt : ℝ} (hg : 1 < g) (hx : 0 < dx) (ht : 0 ≤ dt)
    (u : Array (EulerState ℝ)) (domain : ∀ i : Fin u.size, u[i] ∈ eulerLineDomain g)
    (faces : ∀ i : Fin u.size, eulerLineFaceEntropy g u[i] u[nextIdx i])
    (cfl : ∀ i : Fin u.size,
      (dt/dx) * (eulerLineSpeed g u[prevIdx i] u[i] + eulerLineSpeed g u[i] u[nextIdx i]) ≤ 1) :
    (∀ i : Fin u.size, eulerLineNext dx g dt u i ∈ eulerLineDomain g) ∧
    ∑ i : Fin u.size, dx * eulerLineEntropy g (eulerLineNext dx g dt u i) ≤
      ∑ i : Fin u.size, dx * eulerLineEntropy g u[i] := by
  have localBound (i : Fin u.size) := eulerLineFirstOrder_localEntropy hg hx ht u i (domain i) (faces i)
    (by simpa only [nextOfPrevious] using faces (prevIdx i)) (cfl i)
  refine ⟨fun i => (localBound i).1, ?_⟩
  let q (i : Fin u.size) := eulerLineQ g u[i] u[nextIdx i]
  have bound (i : Fin u.size) :
      dx * eulerLineEntropy g (eulerLineNext dx g dt u i) ≤
        dx * (eulerLineEntropy g u[i] - (dt/dx) * (q i - q (prevIdx i))) := by
    apply mul_le_mul_of_nonneg_left _ hx.le
    simpa only [q, nextOfPrevious] using (localBound i).2
  have summed := Finset.sum_le_sum (s := Finset.univ) fun i _ => bound i
  simpa only [mul_sub, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, sum_prevIdx, sub_self, mul_zero,
    sub_zero] using summed

/-- Two incident face contributions convert the MD64 face cap to the cell theorem's cap. -/
theorem eulerLineLocalCfl_of_faceCaps {dx dt aₗ aᵣ : ℝ}
    (left : dt * (aₗ / dx) ≤ 1 / 2) (right : dt * (aᵣ / dx) ≤ 1 / 2) :
    (dt/dx) * (aₗ + aᵣ) ≤ 1 := by
  have eq : (dt/dx) * (aₗ + aᵣ) = dt * (aₗ/dx) + dt * (aᵣ/dx) := by ring
  linarith only [eq, left, right]

/-- Every first-order Euler FE input has a checked face inequality and cell CFL. -/
def eulerLineEntropyReady (g dx dt : ℝ) (u : Array (EulerState ℝ)) : Prop :=
  ∀ i : Fin u.size,
    eulerLineFaceEntropy g u[i] u[nextIdx i] ∧
    (dt/dx) * (eulerLineSpeed g u[prevIdx i] u[i] + eulerLineSpeed g u[i] u[nextIdx i]) ≤ 1

abbrev EulerLineField (n : Nat) := Fin n → EulerState ℝ

def eulerLineFieldForward {n : Nat} (dx g dt : ℝ) (u : EulerLineField n) : EulerLineField n :=
  fun i => eulerLineNext dx g dt (Array.ofFn u) (Fin.cast Array.size_ofFn.symm i)

private theorem eulerLineFieldArray {n : Nat} (dx g dt : ℝ) (u : EulerLineField n) :
    Array.ofFn (eulerLineFieldForward dx g dt u) = realEulerLineForward .firstOrder dx g 0 dt (Array.ofFn u) := by
  apply Array.ext
  · simp only [Array.size_ofFn, eulerLineForward_firstOrder_size]
  intro i hi hj
  simp only [Array.getElem_ofFn, eulerLineFieldForward, eulerLineNext, Fin.val_cast]

private theorem eulerLineArray_blend {n : Nat} (a b : ℝ) (x y : EulerLineField n) :
    eulerBlend a (Array.ofFn x) b (Array.ofFn y) = Array.ofFn (a • x + b • y) := by
  apply Array.ext
  · simp [eulerBlend]
  intro i hi hj
  simp only [eulerBlend, Array.getElem_zipWith, Array.getElem_ofFn, Pi.add_apply, Pi.smul_apply]
  rfl

theorem eulerLineFieldSSP_eq_nativeProfile {n : Nat} (dx g dt : ℝ) (u : EulerLineField n) :
    Array.ofFn (Time.SSP.ssprk3 (eulerLineFieldForward dx g dt) u) =
      (stages (realEulerLineForward .firstOrder dx g 0 dt) eulerBlend (Array.ofFn u))[5] := by
  rw [stages_last, FV1DDriver.observedStep_eq_legacy]
  unfold Time.SSP.ssprk3
  rw [← eulerLineArray_blend, eulerLineFieldArray, ← eulerLineArray_blend,
    eulerLineFieldArray, eulerLineFieldArray]
  rfl

private theorem cast_line_prev {n m : Nat} (h : n = m) (i : Fin n) :
    Fin.cast h (prevIdx i) = prevIdx (Fin.cast h i) := by
  subst m
  rfl

private theorem eulerLineArray_cast_prev {n : Nat} (u : EulerLineField n) (i : Fin n) :
    prevIdx (Fin.cast Array.size_ofFn.symm i) =
      Fin.cast (n := n) (m := (Array.ofFn u).size) Array.size_ofFn.symm (prevIdx i) := by
  exact (cast_line_prev Array.size_ofFn.symm i).symm

private theorem eulerLineFieldLocal {n : Nat} {dx g dt : ℝ} (hg : 1 < g) (hx : 0 < dx) (ht : 0 ≤ dt)
    (u : EulerLineField n) (i : Fin n) (mean : u i ∈ eulerLineDomain g)
    (guard : eulerLineEntropyReady g dx dt (Array.ofFn u)) :
    eulerLineFieldForward dx g dt u i ∈ eulerLineDomain g ∧
    eulerLineEntropy g (eulerLineFieldForward dx g dt u i) ≤ eulerLineEntropy g (u i) -
      (dt/dx) * (eulerLineQ g (u i) (u (nextIdx i)) - eulerLineQ g (u (prevIdx i)) (u i)) := by
  let j : Fin (Array.ofFn u).size := Fin.cast Array.size_ofFn.symm i
  have observed : (Array.ofFn u)[j] = u i := by
    simp only [j, Fin.getElem_fin, Fin.val_cast, Array.getElem_ofFn]
  have first := eulerLineFirstOrder_localEntropy hg hx ht (Array.ofFn u) j (observed.symm ▸ mean) (guard j).1
    (by simpa only [nextOfPrevious] using (guard (prevIdx j)).1) (guard j).2
  have read (k : Fin n) : (Array.ofFn u)[Fin.cast Array.size_ofFn.symm k] = u k := by
    simp only [Fin.getElem_fin, Fin.val_cast, Array.getElem_ofFn]
  change eulerLineNext dx g dt (Array.ofFn u) j ∈ eulerLineDomain g ∧
    eulerLineEntropy g (eulerLineNext dx g dt (Array.ofFn u) j) ≤ _
  simpa only [j, ← eulerLine_cast_next, eulerLineArray_cast_prev, read] using first

theorem eulerLineFieldSSP_localEntropy {n : Nat} {dx g dt : ℝ} (hg : 1 < g) (hx : 0 < dx) (ht : 0 ≤ dt)
    (u : EulerLineField n) (i : Fin n) (mean : u i ∈ eulerLineDomain g)
    (first : eulerLineEntropyReady g dx dt (Array.ofFn u))
    (second : eulerLineEntropyReady g dx dt (Array.ofFn (eulerLineFieldForward dx g dt u)))
    (third : eulerLineEntropyReady g dx dt
      (Array.ofFn ((3/4 : ℝ) • u + (1/4 : ℝ) • eulerLineFieldForward dx g dt (eulerLineFieldForward dx g dt u)))) :
    let f : EulerLineField n → EulerLineField n := eulerLineFieldForward dx g dt
    let middle := (3/4 : ℝ) • u + (1/4 : ℝ) • f (f u)
    let divergence := fun (q : EulerLineField n) => eulerLineQ g (q i) (q (nextIdx i)) -
      eulerLineQ g (q (prevIdx i)) (q i)
    Time.SSP.ssprk3 f u i ∈ eulerLineDomain g ∧
    eulerLineEntropy g (Time.SSP.ssprk3 f u i) ≤ eulerLineEntropy g (u i) -
      (dt/dx) * ((divergence u + divergence (f u))/6 + (2/3) * divergence middle) := by
  dsimp only
  let f : EulerLineField n → EulerLineField n := eulerLineFieldForward dx g dt
  let middle := (3/4 : ℝ) • u + (1/4 : ℝ) • f (f u)
  have convex : ConvexOn ℝ (eulerLineDomain g) (eulerLineEntropy g) := physicalEulerLineEntropy_convex hg
  have h₁ := eulerLineFieldLocal hg hx ht u i mean first
  have h₂ := eulerLineFieldLocal hg hx ht (f u) i h₁.1 second
  have hm : middle i ∈ eulerLineDomain g :=
    convex.1 mean h₂.1 (show 0 ≤ (3/4 : ℝ) by norm_num) (show 0 ≤ (1/4 : ℝ) by norm_num) (by norm_num)
  have h₄ := eulerLineFieldLocal hg hx ht middle i hm third
  have balance := eulerSSP_localBalance convex mean h₂.1 h₄.1 h₁.2 h₂.2 h₄.2
  refine ⟨balance.1, balance.2.trans_eq ?_⟩
  ring

private def eulerLineComponentTotal {n : Nat} (dx : ℝ) (k : Fin 3) : EulerLineField n →ₗ[ℝ] ℝ where
  toFun := fun u => ∑ i, dx * u i k
  map_add' u v := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem eulerLineFieldForward_conserved {n : Nat} (dx g dt : ℝ) (k : Fin 3) (u : EulerLineField n) :
    eulerLineComponentTotal dx k (eulerLineFieldForward dx g dt u) = eulerLineComponentTotal dx k u := by
  let index : Fin n ≃ Fin (Array.ofFn u).size := finCongr Array.size_ofFn.symm
  have lhs (i : Fin n) :
      dx * eulerLineFieldForward dx g dt u i k = dx * eulerLineNext dx g dt (Array.ofFn u) (index i) k := rfl
  have rhs (i : Fin n) : dx * u i k = dx * (Array.ofFn u)[index i] k := by
    simp only [index, finCongr_apply, Fin.getElem_fin, Fin.val_cast, Array.getElem_ofFn]
  change (∑ i : Fin n, dx * eulerLineFieldForward dx g dt u i k) = ∑ i : Fin n, dx * u i k
  simp only [lhs, rhs]
  rw [Equiv.sum_comp index (fun i => dx * eulerLineNext dx g dt (Array.ofFn u) i k),
    Equiv.sum_comp index (fun i => dx * (Array.ofFn u)[i] k)]
  exact eulerLineFirstOrder_conserved dx g dt _ k

theorem eulerLineFieldSSP_conserved {n : Nat} (dx g dt : ℝ) (k : Fin 3) (u : EulerLineField n) :
    ∑ i : Fin n, dx * Time.SSP.ssprk3 (eulerLineFieldForward dx g dt) u i k =
      ∑ i : Fin n, dx * u i k :=
  Time.SSP.ssprk3_linear (eulerLineFieldForward dx g dt) (eulerLineComponentTotal dx k)
    (eulerLineFieldForward_conserved dx g dt k) u

theorem eulerLineFieldSSP_globalEntropy {n : Nat} {dx g dt : ℝ} (hg : 1 < g) (hx : 0 < dx) (ht : 0 ≤ dt)
    (u : EulerLineField n) (mean : ∀ i, u i ∈ eulerLineDomain g)
    (first : eulerLineEntropyReady g dx dt (Array.ofFn u))
    (second : eulerLineEntropyReady g dx dt (Array.ofFn (eulerLineFieldForward dx g dt u)))
    (third : eulerLineEntropyReady g dx dt
      (Array.ofFn ((3/4 : ℝ) • u + (1/4 : ℝ) • eulerLineFieldForward dx g dt (eulerLineFieldForward dx g dt u)))) :
    ∑ i : Fin n, dx * eulerLineEntropy g (Time.SSP.ssprk3 (eulerLineFieldForward dx g dt) u i) ≤
      ∑ i : Fin n, dx * eulerLineEntropy g (u i) := by
  let f : EulerLineField n → EulerLineField n := eulerLineFieldForward dx g dt
  let middle := (3/4 : ℝ) • u + (1/4 : ℝ) • f (f u)
  let q (v : EulerLineField n) (i : Fin n) := eulerLineQ g (v i) (v (nextIdx i))
  let total (i : Fin n) := (q u i + q (f u) i)/6 + (2/3) * q middle i
  have cell (i : Fin n) :
      dx * eulerLineEntropy g (Time.SSP.ssprk3 f u i) ≤
        dx * (eulerLineEntropy g (u i) - (dt/dx) * (total i - total (prevIdx i))) := by
    apply mul_le_mul_of_nonneg_left _ hx.le
    have localBalance := (eulerLineFieldSSP_localEntropy hg hx ht u i (mean i) first second third).2
    simpa only [f, total, q, middle, nextOfPrevious] using localBalance.trans_eq (by
      ring)
  have summed := Finset.sum_le_sum (s := Finset.univ) fun i _ => cell i
  simpa only [mul_sub, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, sum_prevIdx, sub_self, mul_zero,
    sub_zero] using summed

end CFDLean.Exec.FV.Contracts.Multidimensional
