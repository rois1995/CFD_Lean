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
private theorem max_fits {x y : Eval p} {a b : ℝ} (hx : x.Fits a) (hy : y.Fits b) :
    (Scalar.max x y).Fits (max a b) := binary_fits (fun _ _ _ _ => maximum_encloses p) hx hy

private theorem constant_fits (p : Nat) (q : ℚ) : (constant p q).Fits (q : ℝ) :=
  round_encloses p le_rfl le_rfl

private theorem zero_fits (p : Nat) : (0 : Eval p).Fits (0 : ℝ) := by
  change (constant p 0).Fits (0 : ℝ)
  simpa only [Rat.cast_zero] using constant_fits p 0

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

end CFDLean.Exec.E1.Interval
