import CFDLean.Exec.FV.Contracts.Multidimensional.EulerCartesianSpatial
import CFDLean.Exec.FV.Contracts.Multidimensional.BurgersChecker

/-! Margins, actual used traces and CFL through all Cartesian Euler stages. -/

namespace CFDLean.Exec.FV.Contracts.Multidimensional

open CFDLean.Exec.E1.Interval
open CFDLean.PeriodicMesh2D (cellIndex faceIndex)
open Mesh2D (Values Area)
open CartesianEuler (State)
open scoped CFDLean.Exec.E1.Interval

variable {p n : Nat}

def cartesianEulerLimiterChecks (u : Values (State (Eval p)) (n * n)) :
    Except Refusal (Array (Array Unit)) :=
  auditEvery fun f =>
    let c := cellIndex n ((faceIndex n).symm f).2
    auditEvery fun k => (auditEulerCartesianSlope u c f k).mapError .interval

private theorem cartesianEulerLimiterChecks_sound {u : Values (State (Eval p)) (n * n)} {out}
    (checked : cartesianEulerLimiterChecks u = .ok out) (c : Fin (n * n)) (f : Fin (2 * (n * n))) (k : Fin 4) :
    auditEulerCartesianSlope u c f k = .ok () := by
  let d := ((faceIndex n).symm f).1
  let q := (cellIndex n).symm c
  obtain ⟨col, good⟩ := auditEvery_sound checked (faceIndex n (d, q))
  obtain ⟨⟨⟩, got⟩ := auditEvery_sound good k
  have same : Reconstruction2D.directionalNeighbors c (faceIndex n (d, q)) =
      Reconstruction2D.directionalNeighbors c f := by
    simp [Reconstruction2D.directionalNeighbors, d]
  simp only [Equiv.symm_apply_apply] at got
  have cell : cellIndex n q = c := (cellIndex n).apply_symm_apply c
  rw [cell] at got
  change (auditEulerCartesianSlope u c (faceIndex n (d, q)) k).mapError Refusal.interval = .ok () at got
  have selected : auditEulerCartesianSlope u c (faceIndex n (d, q)) k = auditEulerCartesianSlope u c f k := by
    simp only [auditEulerCartesianSlope, eulerCartesianSlopeProduct, same]
  rw [selected] at got
  cases h : auditEulerCartesianSlope u c f k with
  | error msg => simp [h, Except.mapError] at got
  | ok r => cases r; rfl

variable {left : Mesh2D.Mesh (Eval p) (n * n) (2 * (n * n)) 0}
variable {right : Mesh2D.Mesh ℝ (n * n) (2 * (n * n)) 0}

def intervalEulerCartesianPoints (grid : Mesh2D.Mesh (Eval p) (n * n) (2 * (n * n)) 0)
    (t : Indexed2D.Topology (Eval p) (n * n) (2 * (n * n)) 0)
    (seam : Mesh2D.Periodic.SeamData (Eval p) n) (method : CartesianEuler.Method) (gamma epsilon : Eval p)
    (rule : CartesianWeno.Quadrature (Eval p)) (u : Values (State (Eval p)) (n * n))
    (expectedBranch : Option Lean.Json := none) :
    Except Refusal (Values (EulerFacePoints (Eval p)) (2 * (n * n))) := do
  let m := intervalEulerCartesianModel gamma
  match method with
  | .firstOrder => return eulerCartesianPlainPoints grid t seam m none u
  | .vanLeer =>
    let _ ← cartesianEulerLimiterChecks u
    let _ ← auditEvery fun c => auditEulerCartesianChoices gamma (eulerCartesianRawCell grid t u c)
    return eulerCartesianPlainPoints grid t seam m (some (Reconstruction2D.directional grid t .vanLeer)) u
  | .weno =>
    let raw := eulerCartesianWenoCandidates grid epsilon rule u
    let _ ← auditEulerWenoSides gamma raw
    unless expectedBranch.all (· == eulerCartesianWenoBranchLog (n := n) (intervalEulerCartesianValid gamma) raw) do
      throw Refusal.branchMismatch
    return eulerCartesianWenoSelect grid (intervalEulerCartesianValid gamma) u raw

theorem intervalEulerCartesianPoints_related
    (lt : Indexed2D.Topology (Eval p) (n * n) (2 * (n * n)) 0)
    (rt : Indexed2D.Topology ℝ (n * n) (2 * (n * n)) 0)
    (ls : Mesh2D.Periodic.SeamData (Eval p) n) (rs : Mesh2D.Periodic.SeamData ℝ n)
    (geometry : GeometryRelation Eval.Fits left right) (method : CartesianEuler.Method)
    {gamma epsilon : Eval p} {g e : ℝ} (hg : gamma.Fits g) (he : epsilon.Fits e)
    {rule : CartesianWeno.Quadrature (Eval p)} {exactRule : CartesianWeno.Quadrature ℝ}
    (quadrature : RuleRelated rule exactRule)
    {u : Values (State (Eval p)) (n * n)} {v : Values (State ℝ) (n * n)} (held : RelatedValues EulerCartesianFits u v)
    {out : Values (EulerFacePoints (Eval p)) (2 * (n * n))} {expectedBranch : Option Lean.Json}
    (success : intervalEulerCartesianPoints left lt ls method gamma epsilon rule u expectedBranch = .ok out) :
    RelatedValues EulerFacePointsFits out (eulerCartesianPoints right rt rs method (realEulerCartesianModel g) e exactRule v) := by
  cases method
  · cases success
    intro f
    simp only [eulerCartesianPoints, eulerCartesianPlainPoints, CartesianEuler.withTraces,
      Fin.getElem_fin, Vector.getElem_ofFn]
    constructor <;> intro k <;> simp only [Fin.getElem_fin, Vector.getElem_replicate, Indexed2D.incidentCell]
    · change EulerCartesianFits (u.get left.interior[f].owner) (v.get right.interior[f].owner)
      rw [← geometry.owner f]
      exact held left.interior[f].owner
    · change EulerCartesianFits (u.get left.interior[f].neighbor) (v.get right.interior[f].neighbor)
      rw [← geometry.neighbor f]
      exact held left.interior[f].neighbor
  · let checks := auditEvery (fun c => auditEulerCartesianChoices gamma (eulerCartesianRawCell left lt u c))
    change (do
      let _ ← cartesianEulerLimiterChecks u
      let _ ← checks
      pure (eulerCartesianPlainPoints left lt ls (intervalEulerCartesianModel gamma)
        (some (Reconstruction2D.directional left lt .vanLeer)) u)) = .ok out at success
    cases sign : cartesianEulerLimiterChecks u with
    | error msg => simp [sign, bind, Except.bind] at success
    | ok signs =>
      cases branch : checks with
      | error msg => simp [sign, branch, bind, Except.bind] at success
      | ok choices =>
        simp only [sign, branch, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at success
        subst out
        intro f
        have atFace (side : Bool) := eulerCartesianMusclTrace_related lt rt geometry ls rs hg held
          (cartesianEulerLimiterChecks_sound sign) (auditEvery_sound branch) (.inl (f, side))
        change EulerFacePointsFits
          ((CartesianEuler.withTraces left lt (intervalEulerCartesianModel gamma)
            (some (Reconstruction2D.directional left lt .vanLeer)) (Reconstruction2D.stencilCells ls) u
            (fun read => Vector.ofFn fun f => (Vector.replicate 3 (read (.inl (f, false))),
              Vector.replicate 3 (read (.inl (f, true)))))).get f)
          ((CartesianEuler.withTraces right rt (realEulerCartesianModel g)
            (some (Reconstruction2D.directional right rt .vanLeer)) (Reconstruction2D.stencilCells rs) v
            (fun read => Vector.ofFn fun f => (Vector.replicate 3 (read (.inl (f, false))),
              Vector.replicate 3 (read (.inl (f, true)))))).get f)
        simp only [CartesianEuler.withTraces, LiftedTraces.use, ofFn_get]
        constructor <;> intro k <;> simp only [Fin.getElem_fin, Vector.getElem_replicate]
        · exact atFace false
        · exact atFace true
  · let raw := eulerCartesianWenoCandidates left epsilon rule u
    change (do
      let _ ← auditEulerWenoSides gamma raw
      unless expectedBranch.all (· == eulerCartesianWenoBranchLog (n := n) (intervalEulerCartesianValid gamma) raw) do
        throw Refusal.branchMismatch
      pure (eulerCartesianWenoSelect left (intervalEulerCartesianValid gamma) u raw)) = .ok out at success
    cases checked : auditEulerWenoSides gamma raw with
    | error msg => simp [checked, bind, Except.bind] at success
    | ok choices =>
      by_cases good : expectedBranch.all (· == eulerCartesianWenoBranchLog (n := n) (intervalEulerCartesianValid gamma) raw)
      · simp [checked, good, bind, Except.bind, pure, Except.pure] at success
        subst out
        change RelatedValues EulerFacePointsFits _ (CartesianWeno.faceSamples _ _ _ _ _ _)
        rw [← eulerCartesianWenoSelect_eq_shared]
        exact eulerCartesianWenoSelect_related hg geometry held
          (eulerCartesianWenoCandidates_related he geometry quadrature held) checked
      · simp [checked, good, bind, Except.bind, throw] at success

def eulerCartesianRates {α : Type} [Scalar α] [∀ k, OfNat α k]
    (grid : Mesh2D.Mesh α (n * n) (2 * (n * n)) 0)
    (t : Indexed2D.Topology α (n * n) (2 * (n * n)) 0)
    (method : CartesianEuler.Method) (m : Model α (Area α) (State α)) (points : Values (EulerFacePoints α) (2 * (n * n))) :
    Values α (n * n) :=
  let coeff := eulerCartesianCoefficients grid method m points
  (cellRates (Indexed2D.cellIndex grid t) Scalar.two (Indexed2D.faceValues coeff.get Fin.elim0)).cast (by simp)

theorem eulerCartesianRates_related (lt : Indexed2D.Topology (Eval p) (n * n) (2 * (n * n)) 0)
    (rt : Indexed2D.Topology ℝ (n * n) (2 * (n * n)) 0) (geometry : GeometryRelation Eval.Fits left right)
    (method : CartesianEuler.Method) {gamma : Eval p} {g : ℝ} (hg : gamma.Fits g)
    {u : Values (EulerFacePoints (Eval p)) (2 * (n * n))} {v : Values (EulerFacePoints ℝ) (2 * (n * n))}
    (held : RelatedValues EulerFacePointsFits u v) :
    RelatedValues Eval.Fits (eulerCartesianRates left lt method (intervalEulerCartesianModel gamma) u)
      (eulerCartesianRates right rt method (realEulerCartesianModel g) v) := by
  intro i
  have coefficients (f : Fin (2 * (n * n))) :
      ((eulerCartesianCoefficients left method (intervalEulerCartesianModel gamma) u).get f).Fits
        ((eulerCartesianCoefficients right method (realEulerCartesianModel g) v).get f) :=
    eulerCartesianCoefficients_related hg geometry method held f
  have two : (Scalar.two : Eval p).Fits (Scalar.two : ℝ) := evalNat_fits 2
  simpa only [eulerCartesianRates, Fin.getElem_fin, Vector.getElem_cast] using
    (cellRates_related lt rt geometry coefficients (evalNat_fits 0)
      two Eval.fitsAdd Eval.fitsMul Eval.fitsDiv i)

private def auditEulerCartesianUsed (gamma : Eval p) (points : Values (EulerFacePoints (Eval p)) (2 * (n * n))) :
    Except Refusal (Array (Array Unit)) :=
  auditEvery fun f => auditEvery fun k => do
    auditEulerCartesianMargins gamma ((points.get f).1.get k)
    auditEulerCartesianMargins gamma ((points.get f).2.get k)

noncomputable def realEulerCartesianPoints (h : 2 ≤ n) (method : CartesianEuler.Method) (g epsilon : ℝ)
    (u : Values (State ℝ) (n * n)) : Values (EulerFacePoints ℝ) (2 * (n * n)) :=
  eulerCartesianPoints (Mesh2D.PeriodicMUSCL.realMesh h 0) (Periodic2D.generatedTopology n (fun k => (k : ℝ)) 0)
    (Mesh2D.PeriodicMUSCL.realSeam h 0) method (realEulerCartesianModel g) epsilon Blocks.gaussLegendre3 u

noncomputable def realEulerCartesianRates (h : 2 ≤ n) (method : CartesianEuler.Method) (g epsilon : ℝ)
    (u : Values (State ℝ) (n * n)) : Values ℝ (n * n) :=
  eulerCartesianRates (Mesh2D.PeriodicMUSCL.realMesh h 0) (Periodic2D.generatedTopology n (fun k => (k : ℝ)) 0)
    method (realEulerCartesianModel g) (realEulerCartesianPoints h method g epsilon u)

noncomputable def realEulerCartesianForward (h : 2 ≤ n) (method : CartesianEuler.Method) (g epsilon dt : ℝ)
    (u : Values (State ℝ) (n * n)) : Values (State ℝ) (n * n) :=
  CartesianEuler.forward (Mesh2D.PeriodicMUSCL.realMesh h 0) (Periodic2D.generatedTopology n (fun k => (k : ℝ)) 0)
    (Mesh2D.PeriodicMUSCL.realSeam h 0) method (realEulerCartesianModel g) epsilon Blocks.gaussLegendre3 dt u

def intervalEulerCartesianForward (h : 2 ≤ n) (method : CartesianEuler.Method) (gamma epsilon dt : Eval p)
    (u : Values (State (Eval p)) (n * n)) (expectedBranch : Option Lean.Json := none) :
    Except Refusal (Values (State (Eval p)) (n * n)) := do
  let grid := intervalGrid p h
  let t := intervalTopology p n
  let m := intervalEulerCartesianModel gamma
  let rule := intervalRule p
  let _ ← auditEvery fun i => auditEulerCartesianMargins gamma (u.get i)
  let points ← intervalEulerCartesianPoints grid t (intervalSeam p h) method gamma epsilon rule u expectedBranch
  let _ ← auditEulerCartesianUsed gamma points
  let _ ← cflChecks dt (eulerCartesianRates grid t method m points)
  let flux := eulerCartesianTransfers grid method m rule points
  return Fixed2D.advanceFromTransfers grid t m 1 dt u flux (Vector.ofFn Fin.elim0)

theorem intervalEulerCartesianForward_sound (h : 2 ≤ n) (method : CartesianEuler.Method)
    {gamma epsilon dt : Eval p} {g e step : ℝ} (hg : gamma.Fits g) (he : epsilon.Fits e) (ht : dt.Fits step)
    {u : Values (State (Eval p)) (n * n)} {v : Values (State ℝ) (n * n)} (held : RelatedValues EulerCartesianFits u v)
    {out : Values (State (Eval p)) (n * n)} {expectedBranch : Option Lean.Json}
    (success : intervalEulerCartesianForward h method gamma epsilon dt u expectedBranch = .ok out) :
    RelatedValues EulerCartesianFits out (realEulerCartesianForward h method g e step v) ∧
    (∀ i, HasEulerCartesianMargins g (v.get i) ∧ step * (realEulerCartesianRates h method g e v).get i ≤ 1 / 2) ∧
    ∀ f k, let points := (realEulerCartesianPoints h method g e v).get f
      HasEulerCartesianMargins g (points.1.get k) ∧ HasEulerCartesianMargins g (points.2.get k) := by
  let grid := intervalGrid p h
  let lt := intervalTopology p n
  let ls := intervalSeam p h
  let rt := Periodic2D.generatedTopology n (fun k => (k : ℝ)) 0
  let rs := Mesh2D.PeriodicMUSCL.realSeam h 0
  let rm := Mesh2D.PeriodicMUSCL.realMesh h 0
  let lm := intervalEulerCartesianModel gamma
  let rule := intervalRule p
  let checkedMeans := auditEvery (fun i : Fin (n * n) => auditEulerCartesianMargins gamma (u.get i))
  change (do
    let _ ← checkedMeans
    let selected ← intervalEulerCartesianPoints grid lt ls method gamma epsilon rule u expectedBranch
    let _ ← auditEulerCartesianUsed gamma selected
    let _ ← cflChecks dt (eulerCartesianRates grid lt method lm selected)
    pure (Fixed2D.advanceFromTransfers grid lt lm 1 dt u
      (eulerCartesianTransfers grid method lm rule selected) (Vector.ofFn Fin.elim0))) = .ok out at success
  cases means : checkedMeans with
  | error msg => simp [means, bind, Except.bind] at success
  | ok measurements =>
    cases points : intervalEulerCartesianPoints grid lt ls method gamma epsilon rule u expectedBranch with
    | error msg => simp [means, points, bind, Except.bind] at success
    | ok selected =>
      cases used : auditEulerCartesianUsed gamma selected with
      | error msg => simp [means, points, used, bind, Except.bind] at success
      | ok margins =>
        cases cfl : cflChecks dt (eulerCartesianRates grid lt method lm selected) with
        | error msg => simp [means, points, used, cfl, bind, Except.bind] at success
        | ok bounds =>
          simp only [means, points, used, cfl, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at success
          subst out
          have geometry : GeometryRelation Eval.Fits grid rm :=
            generatedGeometry_related h (fun k => constant p k) (fun k => by
              simpa only [Rat.cast_natCast] using constant_fits p (k : ℚ)) (evalNat_fits 0)
          have traceFit := intervalEulerCartesianPoints_related lt rt ls rs geometry method hg he (intervalRule_related p)
            held points
          refine ⟨?_, ?_, ?_⟩
          · unfold realEulerCartesianForward CartesianEuler.forward
            rw [← eulerCartesianTransfers_eq_shared]
            exact eulerCartesianAdvance_related lt rt geometry ht held
              (eulerCartesianTransfers_related hg geometry method (intervalRule_related p) traceFit)
          · intro i
            obtain ⟨⟨⟩, good⟩ := auditEvery_sound means i
            exact ⟨auditEulerCartesianMargins_sound hg (held i) good,
              cflChecks_sound ht (eulerCartesianRates_related lt rt geometry method hg traceFit) cfl i⟩
          · intro f k
            obtain ⟨channel, scanned⟩ := auditEvery_sound used f
            obtain ⟨⟨⟩, found⟩ := auditEvery_sound scanned k
            change (do
              auditEulerCartesianMargins gamma ((selected.get f).1.get k)
              auditEulerCartesianMargins gamma ((selected.get f).2.get k)) = .ok () at found
            cases hl : auditEulerCartesianMargins gamma ((selected.get f).1.get k) with
            | error msg => simp [hl, bind, Except.bind] at found
            | ok val =>
              cases val
              refine ⟨auditEulerCartesianMargins_sound hg ((traceFit f).1 k) hl, ?_⟩
              exact auditEulerCartesianMargins_sound hg ((traceFit f).2 k) (by
                change auditEulerCartesianMargins gamma ((selected.get f).2.get k) = .ok ()
                simpa only [hl, bind, Except.bind] using found)

def eulerCartesianBlend {α : Type} [Scalar α] [∀ k, OfNat α k] {count : Nat}
    (m : Model α (Area α) (State α)) (a : α) (x : Values (State α) count)
    (b : α) (y : Values (State α) count) : Values (State α) count :=
  Vector.ofFn fun i => m.add (m.scale a (x.get i)) (m.scale b (y.get i))

def intervalEulerCartesianStages (h : 2 ≤ n) (method : CartesianEuler.Method) (gamma epsilon dt : Eval p)
    (u : Values (State (Eval p)) (n * n)) (observed : Option (Values Lean.Json 3) := none) :
    Except Refusal (Values (Values (State (Eval p)) (n * n)) 6) :=
  let branch (label : Fin 5) := observed.map fun row =>
    row.get (if label.val = 0 then 0 else if label.val = 1 then 1 else 2)
  auditedStages (fun label state => intervalEulerCartesianForward h method gamma epsilon dt state (branch label))
    (fun _ a l b r => .ok (eulerCartesianBlend (intervalEulerCartesianModel gamma) a l b r)) u

noncomputable def realEulerCartesianStages (h : 2 ≤ n) (method : CartesianEuler.Method) (g epsilon dt : ℝ)
    (u : Values (State ℝ) (n * n)) : Values (Values (State ℝ) (n * n)) 6 :=
  stages (realEulerCartesianForward h method g epsilon dt) (eulerCartesianBlend (realEulerCartesianModel g)) u

theorem intervalEulerCartesianStages_sound (h : 2 ≤ n) (method : CartesianEuler.Method)
    {gamma epsilon dt : Eval p} {g e step : ℝ} (hg : gamma.Fits g) (he : epsilon.Fits e) (ht : dt.Fits step)
    {u : Values (State (Eval p)) (n * n)} {v : Values (State ℝ) (n * n)} (held : RelatedValues EulerCartesianFits u v)
    {out : Values (Values (State (Eval p)) (n * n)) 6} {observed : Option (Values Lean.Json 3)}
    (success : intervalEulerCartesianStages h method gamma epsilon dt u observed = .ok out) (slot : Fin 6) :
    RelatedValues EulerCartesianFits out[slot] (realEulerCartesianStages h method g e step v)[slot] := by
  apply auditedStages_related _ _ (RelatedValues EulerCartesianFits) held _ _ success slot
  · intro _ _ _ _ fit ok
    exact (intervalEulerCartesianForward_sound h method hg he ht fit ok).1
  · intro _ a b c d left right x y out ha hb hx hy checked
    cases checked
    intro i
    simp only [eulerCartesianBlend, Fin.getElem_fin, Vector.getElem_ofFn]
    exact eulerCartesianAdd_fits gamma g (eulerCartesianScale_fits gamma g ha (hx i))
      (eulerCartesianScale_fits gamma g hb (hy i))

end CFDLean.Exec.FV.Contracts.Multidimensional
