import CFDLean.Exec.E1.DyadicInterval
import CFDLean.Exec.RealScalar
import CFDLean.Exec.LimiterKernel

namespace CFDLean.Exec.E1.Interval

open CFDLean.Exec

variable {p : Nat} {α β ε : Type*}

/-- Fallible scalar evaluation with a common precision for every rounded primitive. -/
structure Eval (p : Nat) where
  result : Result

def Eval.Fits (x : Eval p) (a : ℝ) : Prop := Encloses x.result a

private def unary (f : Dyadic → Result) (x : Eval p) : Eval p :=
  ⟨x.result.bind f⟩

private def binary (f : Dyadic → Dyadic → Result) (x y : Eval p) : Eval p :=
  ⟨do
    let a ← x.result
    let b ← y.result
    f a b⟩

private def constant (p : Nat) (q : ℚ) : Eval p := ⟨round p q q⟩

instance : Scalar (Eval p) where
  toAdd := ⟨binary (add p)⟩
  toSub := ⟨binary (sub p)⟩
  toMul := ⟨binary (mul p)⟩
  toDiv := ⟨binary (div p)⟩
  toNeg := ⟨unary (neg p)⟩
  zero := constant p 0
  abs := unary (absolute p)
  max := binary (maximum p)
  two := constant p 2
  half := constant p (1/2)
  third := constant p (1/3)
  twoThirds := constant p (2/3)
  quarter := constant p (1/4)
  threeQuarters := constant p (3/4)

private theorem unary_fits {f : Dyadic → Result} {g : ℝ → ℝ}
    (hf : ∀ i a, i.Contains a → Encloses (f i) (g a)) {x : Eval p} {a : ℝ}
    (hx : x.Fits a) : (unary f x).Fits (g a) := by
  rcases x with ⟨e | i⟩
  · trivial
  · exact hf i a hx

private theorem binary_fits {f : Dyadic → Dyadic → Result} {g : ℝ → ℝ → ℝ}
    (hf : ∀ i j a b, i.Contains a → j.Contains b → Encloses (f i j) (g a b))
    {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (binary f x y).Fits (g a b) := by
  rcases x with ⟨e | i⟩
  · trivial
  · rcases y with ⟨e | j⟩
    · trivial
    · exact hf i j a b hx hy

private theorem add_fits {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (x+y).Fits (a+b) := binary_fits (fun _ _ _ _ => add_encloses p) hx hy
private theorem sub_fits {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (x-y).Fits (a-b) := binary_fits (fun _ _ _ _ => sub_encloses p) hx hy
private theorem mul_fits {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (x*y).Fits (a*b) := binary_fits (fun _ _ _ _ => mul_encloses p) hx hy
private theorem div_fits {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (x/y).Fits (a/b) := binary_fits (fun _ _ _ _ => div_encloses p) hx hy
private theorem neg_fits {x : Eval p} {a : ℝ} (hx : x.Fits a) :
    (-x).Fits (-a) := unary_fits (fun _ _ => neg_encloses p) hx
private theorem abs_fits {x : Eval p} {a : ℝ} (hx : x.Fits a) :
    (Scalar.abs x).Fits |a| := unary_fits (fun _ _ => absolute_encloses p) hx
private theorem max_fits {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (Scalar.max x y).Fits (max a b) := binary_fits (fun _ _ _ _ => maximum_encloses p) hx hy

private theorem constant_fits (p : Nat) (q : ℚ) : (constant p q).Fits (q : ℝ) :=
  round_encloses p le_rfl le_rfl

private theorem zero_fits (p : Nat) : (0 : Eval p).Fits (0 : ℝ) := by
  change (constant p 0).Fits (0 : ℝ)
  simpa only [Rat.cast_zero] using constant_fits p 0

private theorem two_fits (p : Nat) : (Scalar.two : Eval p).Fits (Scalar.two : ℝ) := by
  change (constant p 2).Fits (2 : ℝ)
  simpa only [Rat.cast_ofNat] using constant_fits p 2

theorem scalar_min_encloses {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (Scalar.min x y).Fits (Scalar.min a b) :=
  neg_fits (max_fits (neg_fits hx) (neg_fits hy))

theorem maxmodSame_encloses {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (Scalar.maxmodSame x y).Fits (Scalar.maxmodSame a b) := by
  exact add_fits (max_fits (zero_fits p) (max_fits hx hy))
    (scalar_min_encloses (zero_fits p) (scalar_min_encloses hx hy))

structure ArrayRel (r : α → β → Prop) (xs : Array α) (ys : Array β) : Prop where
  size_eq : xs.size = ys.size
  cell : ∀ i (hx : i < xs.size) (hy : i < ys.size), r xs[i] ys[i]

abbrev Enclosed (xs : Array Dyadic) (ys : Array ℝ) : Prop := ArrayRel Dyadic.Contains xs ys
abbrev EvalArray (xs : Array (Eval p)) (ys : Array ℝ) : Prop := ArrayRel Eval.Fits xs ys

private theorem flux_fits {x : Eval p} {a : ℝ} (hx : x.Fits a) :
    (Scalar.burgersFlux x).Fits (Scalar.burgersFlux a) :=
  div_fits (mul_fits hx hx) (two_fits p)

private theorem face_fits {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (Scalar.rusanov x y).Fits (Scalar.rusanov a b) := by
  have two := two_fits p
  exact sub_fits (div_fits (add_fits (flux_fits hx) (flux_fits hy)) two)
    (mul_fits (div_fits (max_fits (abs_fits hx) (abs_fits hy)) two) (sub_fits hy hx))

private theorem euler_fits {dx dt : Eval p} {a b : ℝ} {xs : Array (Eval p)} {ys : Array ℝ}
    (hx : dx.Fits a) (ht : dt.Fits b) (hu : EvalArray xs ys) :
    EvalArray (eulerStepArray dx dt xs) (eulerStepArray a b ys) := by
  have hs := hu.size_eq
  refine ⟨by simpa [eulerStepArray] using hs, ?_⟩
  intro i hi hj
  have ix : i < xs.size := by simpa [eulerStepArray] using hi
  have iy : i < ys.size := by simpa [eulerStepArray] using hj
  have center := hu.cell i ix iy
  have right := hu.cell ((i+1) % xs.size) (succ_mod_lt ⟨i, ix⟩)
    (by rw [hs]; exact succ_mod_lt ⟨i, iy⟩)
  have left := hu.cell ((i+xs.size-1) % xs.size) (pred_mod_lt ⟨i, ix⟩)
    (by rw [hs]; exact pred_mod_lt ⟨i, iy⟩)
  have intervalCell := FV1D.Compatibility.uniformBurgersFirstOrder_apply dx dt xs ⟨i, ix⟩
  have realCell := FV1D.Compatibility.uniformBurgersFirstOrder_apply a b ys ⟨i, iy⟩
  change (eulerStepArray dx dt xs)[i]'(hi) = _ at intervalCell
  change (eulerStepArray a b ys)[i]'(hj) = _ at realCell
  rw [intervalCell, realCell]
  simpa only [Fin.getElem_fin, nextIdx, prevIdx, hs] using
    add_fits center (mul_fits ht (div_fits (neg_fits (sub_fits (face_fits center right) (face_fits left center))) hx))

private theorem blend_fits {a b : Eval p} {c d : ℝ} {xs ys : Array (Eval p)} {us vs : Array ℝ}
    (ha : a.Fits c) (hb : b.Fits d) (hx : EvalArray xs us) (hy : EvalArray ys vs) :
    EvalArray (axpby a xs b ys) (axpby c us d vs) := by
  refine ⟨by simp [axpby, hx.size_eq, hy.size_eq], ?_⟩
  intro i hi hj
  simp only [axpby, Array.size_zipWith, Nat.lt_min] at hi hj
  simpa only [axpby, Array.getElem_zipWith] using
    add_fits (mul_fits ha (hx.cell i hi.1 hj.1)) (mul_fits hb (hy.cell i hi.2 hj.2))

private theorem ssprk3_fits {dx dt : Eval p} {a b : ℝ} {xs : Array (Eval p)} {ys : Array ℝ}
    (hx : dx.Fits a) (ht : dt.Fits b) (hu : EvalArray xs ys) :
    EvalArray (ssprk3StepArray dx dt xs) (ssprk3StepArray a b ys) := by
  have h₁ : (Scalar.third : Eval p).Fits (Scalar.third : ℝ) := by
    change (constant p (1/3)).Fits (1/3 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using constant_fits p (1/3)
  have h₂ : (Scalar.twoThirds : Eval p).Fits (Scalar.twoThirds : ℝ) := by
    change (constant p (2/3)).Fits (2/3 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using constant_fits p (2/3)
  have h₃ : (Scalar.threeQuarters : Eval p).Fits (Scalar.threeQuarters : ℝ) := by
    change (constant p (3/4)).Fits (3/4 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using constant_fits p (3/4)
  have h₄ : (Scalar.quarter : Eval p).Fits (Scalar.quarter : ℝ) := by
    change (constant p (1/4)).Fits (1/4 : ℝ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using constant_fits p (1/4)
  exact blend_fits h₁ h₂ hu (euler_fits hx ht (blend_fits h₃ h₄ hu (euler_fits hx ht (euler_fits hx ht hu))))

/-- Success requires a finite enclosure for every cell; no consumed error can survive a primitive. -/
def collect (xs : Array (Eval p)) : Except Failure (Array Dyadic) := xs.mapM Eval.result

private theorem list_mapM_sound {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) :
    ys.length = xs.length ∧ ∀ i (hx : i < xs.length) (hy : i < ys.length), f xs[i] = .ok ys[i] := by
  induction xs generalizing ys with
  | nil => simp_all [pure, Except.pure]
  | cons x xs ih =>
    cases he : f x with
    | error e => simp [List.mapM_cons, he, bind, Except.bind] at h
    | ok v =>
      cases ht : xs.mapM f with
      | error e => simp [List.mapM_cons, he, ht, bind, Except.bind] at h
      | ok zs =>
        simp [List.mapM_cons, he, ht, bind, Except.bind, pure, Except.pure] at h
        subst ys
        obtain ⟨hlen, hcell⟩ := ih ht
        refine ⟨by simp [hlen], fun i hx hy => ?_⟩
        cases i with
        | zero => simpa using he
        | succ i => exact hcell i (by simpa using hx) (by simpa using hy)

theorem mapM_sound {f : α → Except ε β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = .ok ys) : ArrayRel (fun x y => f x = .ok y) xs ys := by
  have hlist : xs.toList.mapM f = .ok ys.toList := by
    rw [← Array.toList_mapM, h]
    rfl
  obtain ⟨hs, hc⟩ := list_mapM_sound hlist
  refine ⟨by simpa using hs.symm, fun i hx hy => ?_⟩
  exact hc i (by simpa using hx) (by simpa using hy)

theorem collect_sound {xs : Array (Eval p)} {ys : Array ℝ} {out : Array Dyadic}
    (hf : EvalArray xs ys) (h : collect xs = .ok out) : Enclosed out ys := by
  have hc := mapM_sound h
  refine ⟨hc.size_eq.symm.trans hf.size_eq, fun i hi hj => ?_⟩
  have hx : i < xs.size := hc.size_eq ▸ hi
  have fit := hf.cell i hx hj
  simpa [Eval.Fits, hc.cell i hx hi, Encloses] using fit

theorem euler_encloses {dx dt : Eval p} {a b : ℝ} {xs : Array (Eval p)} {ys : Array ℝ} {out}
    (hx : dx.Fits a) (ht : dt.Fits b) (hu : EvalArray xs ys)
    (success : collect (eulerStepArray dx dt xs) = .ok out) :
    Enclosed out (eulerStepArray a b ys) :=
  collect_sound (euler_fits hx ht hu) success

theorem ssprk3_encloses {dx dt : Eval p} {a b : ℝ} {xs : Array (Eval p)} {ys : Array ℝ} {out}
    (hx : dx.Fits a) (ht : dt.Fits b) (hu : EvalArray xs ys)
    (success : collect (ssprk3StepArray dx dt xs) = .ok out) :
    Enclosed out (ssprk3StepArray a b ys) :=
  collect_sound (ssprk3_fits hx ht hu) success

end CFDLean.Exec.E1.Interval
