import CFDLean.Exec.E1.LogInterval
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerCartesianArithmetic
import CFDLean.Exec.FV.Contracts.Multidimensional.EulerContactEntropy

/-! Validated Euler Rusanov bar states and the signed physical entropy defect. -/

namespace CFDLean.Exec.FV.Contracts.EulerFace

open CFDLean.Exec.E1.Interval Multidimensional
open CartesianEuler (State pack unpack_pack)
open Mesh2D (Area)

abbrev RealState := Mesh2D.Euler.State ℝ

noncomputable def phi (g : ℝ) (normal : Area ℝ) (a : ℝ) (l r : RealState) : ℝ :=
  physicalEulerEntropy g (rusanovBar (Mesh2D.Euler.physical g normal) a l r) -
    (physicalEulerEntropy g l + physicalEulerEntropy g r) / 2 +
    (eulerEntropyFlux g normal r - eulerEntropyFlux g normal l) / (2 * a)

theorem faceEntropy_iff (g : ℝ) (normal : Area ℝ) (a : ℝ) (l r : RealState) :
    RusanovFaceEntropy (Blocks.euler2DDomain g) (physicalEulerEntropy g)
      (Mesh2D.Euler.physical g normal) (eulerEntropyFlux g normal) a l r ↔
    rusanovBar (Mesh2D.Euler.physical g normal) a l r ∈ Blocks.euler2DDomain g ∧
      phi g normal a l r ≤ 0 := by
  unfold RusanovFaceEntropy phi
  constructor <;> intro h <;> exact ⟨h.1, by linarith only [h.2]⟩

structure Bounds where
  density : E1.Interval.Dyadic
  pressure : E1.Interval.Dyadic
  defect : E1.Interval.Dyadic

def Bounds.Encloses (bounds : Bounds) (g : ℝ) (normal : Area ℝ) (a : ℝ) (l r : RealState) : Prop :=
  let b := rusanovBar (Mesh2D.Euler.physical g normal) a l r
  bounds.density.Contains (b 0) ∧ bounds.pressure.Contains (Mesh2D.Euler.pressure g b) ∧
    bounds.defect.Contains (phi g normal a l r)

inductive FaceRefusal where
  | interval (reason : Failure)
  | nonpositiveRate
  | inadmissibleEndpoint
  | inadmissibleBar
  | ambiguousAdmissibility
  | positiveDefect (bounds : Bounds)
  | ambiguousDefect (bounds : Bounds)

variable {p : Nat}

theorem faceBind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : x.bind f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

def positiveBox (x : Eval p) (invalid : FaceRefusal) : Except FaceRefusal E1.Interval.Dyadic := do
  let box ← x.result.mapError .interval
  match positive box with
  | .yes => return box
  | .no => throw invalid
  | .undecided => throw .ambiguousAdmissibility

theorem positiveBox_sound {x : Eval p} {v : ℝ} (fit : x.Fits v)
    {invalid : FaceRefusal} {box : E1.Interval.Dyadic} (success : positiveBox x invalid = .ok box) :
    box.Contains v ∧ 0 < v := by
  cases h : x.result with
  | error reason => simp [positiveBox, h, Except.mapError, bind, Except.bind] at success
  | ok d =>
    have inside : d.Contains v := by simpa [Eval.Fits, h, Encloses] using fit
    have sound := positive_sound inside
    cases check : positive d with
    | yes =>
      simp only [positiveBox, h, Except.mapError, bind, Except.bind, check, pure,
        Except.pure, Except.ok.injEq] at success
      rw [← success]
      exact ⟨inside, by simpa only [check] using sound⟩
    | no => simp [positiveBox, h, Except.mapError, bind, Except.bind, check, throw] at success
    | undecided => simp [positiveBox, h, Except.mapError, bind, Except.bind, check, throw] at success

private def pressure (g : Eval p) (x : State (Eval p)) : Eval p :=
  Mesh2D.Euler.pressure g x.get

private def admissibleBoxes (g : Eval p) (x : State (Eval p)) (invalid : FaceRefusal) :
    Except FaceRefusal (E1.Interval.Dyadic × E1.Interval.Dyadic) := do
  let rho ← positiveBox (x.get 0) invalid
  let gasPressure ← positiveBox (pressure g x) invalid
  return (rho, gasPressure)

private theorem admissibleBoxes_sound {g : Eval p} {γ : ℝ} (hg : g.Fits γ)
    {x : State (Eval p)} {u : State ℝ} (hx : EulerCartesianFits x u)
    {invalid : FaceRefusal} {bounds : E1.Interval.Dyadic × E1.Interval.Dyadic}
    (h : admissibleBoxes g x invalid = .ok bounds) :
    u.get ∈ Blocks.euler2DDomain γ ∧ bounds.1.Contains (u.get 0) ∧
      bounds.2.Contains (Mesh2D.Euler.pressure γ u.get) := by
  obtain ⟨rho, hr, h⟩ := faceBind_ok h
  obtain ⟨pr, hp, h⟩ := faceBind_ok h
  have hr := positiveBox_sound (hx 0) hr
  have hp := positiveBox_sound (eulerCartesianPressure_fits hg hx) hp
  cases h
  exact ⟨⟨hr.2, hp.2⟩, hr.1, hp.1⟩

private theorem momentum_fits {normal : Area (Eval p)} {n : Area ℝ} (hn : AreaFits normal n)
    {x : State (Eval p)} {u : State ℝ} (hx : EulerCartesianFits x u) :
    (Mesh2D.Euler.normalMomentum x.get normal).Fits (Mesh2D.Euler.normalMomentum u.get n) :=
  Eval.fitsAdd (Eval.fitsMul (hx 1) hn.1) (Eval.fitsMul (hx 2) hn.2)

private theorem physical_fits {g : Eval p} {γ : ℝ} (hg : g.Fits γ)
    {normal : Area (Eval p)} {n : Area ℝ} (hn : AreaFits normal n)
    {x : State (Eval p)} {u : State ℝ} (hx : EulerCartesianFits x u) :
    EulerCartesianFits ((intervalEulerCartesianModel g).flux normal x)
      ((realEulerCartesianModel γ).flux n u) := by
  have m := momentum_fits hn hx
  have v := Eval.fitsDiv m (hx 0)
  have pr := eulerCartesianPressure_fits hg hx
  change EulerCartesianFits (pack (Mesh2D.Euler.physical g normal x.get))
    (pack (Mesh2D.Euler.physical γ n u.get))
  intro k
  rw [unpack_pack, unpack_pack]
  fin_cases k
  · exact m
  · exact Eval.fitsAdd (Eval.fitsMul (hx 1) v) (Eval.fitsMul pr hn.1)
  · exact Eval.fitsAdd (Eval.fitsMul (hx 2) v) (Eval.fitsMul pr hn.2)
  · exact Eval.fitsMul (Eval.fitsAdd (hx 3) pr) v

private def bar (g : Eval p) (normal : Area (Eval p)) (a : Eval p) (l r : State (Eval p)) :
    State (Eval p) :=
  let model := intervalEulerCartesianModel g
  model.sub (model.scale (constant p (1 / 2)) (model.add l r))
    (model.scale (constant p 1 / (constant p 2 * a))
      (model.sub (model.flux normal r) (model.flux normal l)))

private theorem bar_fits {g : Eval p} {γ : ℝ} (hg : g.Fits γ)
    {normal : Area (Eval p)} {n : Area ℝ} (hn : AreaFits normal n)
    {a : Eval p} {s : ℝ} (ha : a.Fits s) {l r : State (Eval p)} {u v : State ℝ}
    (hl : EulerCartesianFits l u) (hr : EulerCartesianFits r v) :
    EulerCartesianFits (bar g normal a l r)
      (pack (rusanovBar (Mesh2D.Euler.physical γ n) s u.get v.get)) := by
  have half : (constant p (1 / 2)).Fits (1 / 2) := by
    simpa using constant_fits p (1 / 2)
  have c : (constant p 1 / (constant p 2 * a)).Fits (1 / (2 * s)) := by
    simpa using Eval.fitsDiv (constant_fits p 1) (Eval.fitsMul (constant_fits p 2) ha)
  have difference := eulerCartesianSub_fits g γ (physical_fits hg hn hr) (physical_fits hg hn hl)
  have related := eulerCartesianSub_fits g γ
    (eulerCartesianScale_fits g γ half (eulerCartesianAdd_fits g γ hl hr))
    (eulerCartesianScale_fits g γ c difference)
  intro k
  unfold bar
  rw [unpack_pack]
  simpa only [realEulerCartesianModel, CartesianEuler.model, Fixed2D.eulerModel,
    Mesh2D.Euler.model, unpack_pack, rusanovBar, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, smul_eq_mul] using related k

private def entropy (terms : Nat) (g : Eval p) (x : State (Eval p)) : Eval p :=
  -x.get 0 * (evalLog terms (pressure g x) - g * evalLog terms (x.get 0))

private theorem entropy_fits (terms : Nat) {g : Eval p} {γ : ℝ} (hg : g.Fits γ)
    {x : State (Eval p)} {u : State ℝ} (hx : EulerCartesianFits x u) :
    (entropy terms g x).Fits (physicalEulerEntropy γ u.get) :=
  Eval.fitsMul (Eval.fitsNeg (hx 0))
    (Eval.fitsSub (evalLog_fits (eulerCartesianPressure_fits hg hx))
      (Eval.fitsMul hg (evalLog_fits (hx 0))))

structure DefectEndpoints (p : Nat) where
  mean : Eval p
  jump : Eval p

def prepareDefect (terms : Nat) (g : Eval p) (normal : Area (Eval p))
    (l r : State (Eval p)) : DefectEndpoints p :=
  let el := entropy terms g l
  let er := entropy terms g r
  let vn (u : State (Eval p)) := Mesh2D.Euler.normalMomentum u.get normal / u.get 0
  ⟨(el + er) / constant p 2, er * vn r - el * vn l⟩

private def defect (terms : Nat) (g : Eval p) (normal : Area (Eval p))
    (l r : State (Eval p)) (a : Eval p) (cached : DefectEndpoints p) : Eval p :=
  entropy terms g (bar g normal a l r) - cached.mean + cached.jump / (constant p 2 * a)

private theorem defect_fits (terms : Nat) {g : Eval p} {γ : ℝ} (hg : g.Fits γ)
    {normal : Area (Eval p)} {n : Area ℝ} (hn : AreaFits normal n)
    {a : Eval p} {s : ℝ} (ha : a.Fits s) {l r : State (Eval p)} {u v : State ℝ}
    (hl : EulerCartesianFits l u) (hr : EulerCartesianFits r v) :
    (defect terms g normal l r a (prepareDefect terms g normal l r)).Fits (phi γ n s u.get v.get) := by
  have hb := entropy_fits terms hg (bar_fits hg hn ha hl hr)
  rw [unpack_pack] at hb
  have two : (constant p 2).Fits (2 : ℝ) := by simpa using constant_fits p 2
  exact Eval.fitsAdd (Eval.fitsSub hb (Eval.fitsDiv
    (Eval.fitsAdd (entropy_fits terms hg hl) (entropy_fits terms hg hr)) two))
    (Eval.fitsDiv (Eval.fitsSub
      (Eval.fitsMul (entropy_fits terms hg hr) (Eval.fitsDiv (momentum_fits hn hr) (hr 0)))
      (Eval.fitsMul (entropy_fits terms hg hl) (Eval.fitsDiv (momentum_fits hn hl) (hl 0))))
      (Eval.fitsMul two ha))

/-- The arithmetic can finish with an inconclusive or positive signed defect. -/
def enclosePreparedFace (terms : Nat) (g : Eval p) (normal : Area (Eval p)) (a : Eval p)
    (l r : State (Eval p)) (cached : DefectEndpoints p) : Except FaceRefusal Bounds := do
  let _ ← positiveBox a .nonpositiveRate
  let _ ← admissibleBoxes g l .inadmissibleEndpoint
  let _ ← admissibleBoxes g r .inadmissibleEndpoint
  let (rho, pr) ← admissibleBoxes g (bar g normal a l r) .inadmissibleBar
  let entropy ← (defect terms g normal l r a cached).result.mapError .interval
  return ⟨rho, pr, entropy⟩

def encloseFace (terms : Nat) (g : Eval p) (normal : Area (Eval p)) (a : Eval p)
    (l r : State (Eval p)) : Except FaceRefusal Bounds :=
  enclosePreparedFace terms g normal a l r (prepareDefect terms g normal l r)

theorem encloseFace_sound (terms : Nat) {g : Eval p} {γ : ℝ} (hg : g.Fits γ)
    {normal : Area (Eval p)} {n : Area ℝ} (hn : AreaFits normal n)
    {a : Eval p} {s : ℝ} (ha : a.Fits s) {l r : State (Eval p)} {u v : State ℝ}
    (hl : EulerCartesianFits l u) (hr : EulerCartesianFits r v) {bounds : Bounds}
    (success : encloseFace terms g normal a l r = .ok bounds) :
    let b := rusanovBar (Mesh2D.Euler.physical γ n) s u.get v.get
    0 < s ∧ u.get ∈ Blocks.euler2DDomain γ ∧ v.get ∈ Blocks.euler2DDomain γ ∧
      b ∈ Blocks.euler2DDomain γ ∧ bounds.density.Contains (b 0) ∧
      bounds.pressure.Contains (Mesh2D.Euler.pressure γ b) ∧ bounds.defect.Contains (phi γ n s u.get v.get) := by
  obtain ⟨rate, rateOk, success⟩ := faceBind_ok success
  obtain ⟨left, leftOk, success⟩ := faceBind_ok success
  obtain ⟨right, rightOk, success⟩ := faceBind_ok success
  obtain ⟨⟨rho, pr⟩, barOk, success⟩ := faceBind_ok success
  obtain ⟨signed, signedOk, success⟩ := faceBind_ok success
  have hb := admissibleBoxes_sound hg (bar_fits hg hn ha hl hr) barOk
  rw [unpack_pack] at hb
  have exactDefect := defect_fits terms hg hn ha hl hr
  cases result : (defect terms g normal l r a (prepareDefect terms g normal l r)).result with
  | error e => simp [result, Except.mapError] at signedOk
  | ok d =>
    simp only [result, Except.mapError, Except.ok.injEq] at signedOk
    subst signed
    cases success
    exact ⟨(positiveBox_sound ha rateOk).2, (admissibleBoxes_sound hg hl leftOk).1,
      (admissibleBoxes_sound hg hr rightOk).1, hb.1, hb.2.1, hb.2.2,
      by simpa [Eval.Fits, result, Encloses] using exactDefect⟩

def acceptEnclosure (calculated : Except FaceRefusal Bounds) : Except FaceRefusal Bounds := do
  let bounds ← calculated
  if bounds.defect.hi ≤ 0 then return bounds
  if 0 < bounds.defect.lo then throw (.positiveDefect bounds)
  throw (.ambiguousDefect bounds)

def verifyFace (terms : Nat) (g : Eval p) (normal : Area (Eval p)) (a : Eval p)
    (l r : State (Eval p)) : Except FaceRefusal Bounds :=
  acceptEnclosure (encloseFace terms g normal a l r)

theorem verifyFace_checked (terms : Nat) {g : Eval p} {γ : ℝ} (hg : g.Fits γ)
    {normal : Area (Eval p)} {n : Area ℝ} (hn : AreaFits normal n)
    {a : Eval p} {s : ℝ} (ha : a.Fits s) {l r : State (Eval p)} {u v : State ℝ}
    (hl : EulerCartesianFits l u) (hr : EulerCartesianFits r v) {bounds : Bounds}
    (success : verifyFace terms g normal a l r = .ok bounds) :
    (0 < s ∧ RusanovFaceEntropy (Blocks.euler2DDomain γ) (physicalEulerEntropy γ)
      (Mesh2D.Euler.physical γ n) (eulerEntropyFlux γ n) s u.get v.get) ∧
        bounds.Encloses γ n s u.get v.get := by
  obtain ⟨checked, enclosure, branch⟩ := faceBind_ok success
  have data := encloseFace_sound terms hg hn ha hl hr enclosure
  have nonpositive : checked.defect.hi ≤ 0 := by
    by_contra fail
    simp [fail, throw, bind, Except.bind] at branch
    split at branch <;> cases branch
  refine ⟨⟨data.1, (faceEntropy_iff γ n s u.get v.get).2
    ⟨data.2.2.2.1, data.2.2.2.2.2.2.2.trans (by exact_mod_cast nonpositive)⟩⟩, ?_⟩
  simp [nonpositive, pure, Except.pure] at branch
  exact branch ▸ data.2.2.2.2

theorem verifyFace_sound (terms : Nat) {g : Eval p} {γ : ℝ} (hg : g.Fits γ)
    {normal : Area (Eval p)} {n : Area ℝ} (hn : AreaFits normal n)
    {a : Eval p} {s : ℝ} (ha : a.Fits s) {l r : State (Eval p)} {u v : State ℝ}
    (hl : EulerCartesianFits l u) (hr : EulerCartesianFits r v) {bounds : Bounds}
    (success : verifyFace terms g normal a l r = .ok bounds) :
    0 < s ∧ RusanovFaceEntropy (Blocks.euler2DDomain γ) (physicalEulerEntropy γ)
      (Mesh2D.Euler.physical γ n) (eulerEntropyFlux γ n) s u.get v.get :=
  (verifyFace_checked terms hg hn ha hl hr success).1

end CFDLean.Exec.FV.Contracts.EulerFace
