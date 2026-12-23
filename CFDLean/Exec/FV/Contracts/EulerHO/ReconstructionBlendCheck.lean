import CFDLean.Exec.FV.Contracts.EulerHO.NativeReconstructionAllowance
import CFDLean.Exec.FV.Contracts.EulerHO.ReconstructionBlendFlux
import CFDLean.Exec.FV.Contracts.EulerHO.BlendCellCheck

/-! The native comparator reads all incident applied transfers at the checked cell. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open EulerBoundary E1.Interval
open Mesh2D (Values)

structure ReconstructionCellCheck where
  output : NativeState
  density : ℚ
  pressure : ℚ
  precision : Option Nat
  budget : Option E1.Interval.Dyadic
  unbudgeted : Option E1.Interval.Dyadic
  residual : Option E1.Interval.Dyadic
  reason : Option String
  identity : Option String := none

private def interval (p : Nat) (q : ℚ) : Eval p := ⟨round p q q⟩

def reconstructionUnbudgeted (p : Nat) (gamma scale : ℚ)
    (before after : CartesianEuler.State ℚ) (outgoing : Eval p) : Eval p :=
  let terms := epoLogTerms p
  let increment := if before == after then 0 else
    stateEntropy p terms gamma after - stateEntropy p terms gamma before
  increment + interval p scale * outgoing

theorem reconstructionUnbudgeted_sound (p : Nat) (gamma scale : ℚ)
    (before after : CartesianEuler.State ℚ) (outgoing : Eval p) {flux : ℝ} (fit : outgoing.Fits flux) :
    (reconstructionUnbudgeted p gamma scale before after outgoing).Fits
      (Multidimensional.physicalEulerEntropy gamma (EulerFace.castState after.get) -
       Multidimensional.physicalEulerEntropy gamma (EulerFace.castState before.get) + (scale : ℝ)*flux) := by
  unfold reconstructionUnbudgeted
  apply Eval.fitsAdd _ (Eval.fitsMul (Eval.fitsConstant p scale) fit)
  split
  · have same : before = after := beq_iff_eq.mp ‹_›
    subst before
    rw [sub_self]
    change (⟨round p 0 0⟩ : Eval p).Fits (0 : ℝ)
    simpa only [Rat.cast_zero] using Eval.fitsConstant p 0
  · exact Eval.fitsSub (stateEntropy_sound p (epoLogTerms p) gamma after)
      (stateEntropy_sound p (epoLogTerms p) gamma before)

def signedReconstructionFold {α : Type} {p : Nat} (incidences : Array α)
    (incoming : α → Bool) (charge : α → Eval p) : Eval p :=
  incidences.foldl (fun total item =>
    if incoming item then total - charge item else total + charge item) 0

/-- The native incident fold uses the same oriented sign as the real
transport, including on the incoming side of every internal face. -/
theorem signedReconstructionFold_sound {α : Type} {p : Nat}
    (incidences : Array α) (incoming : α → Bool) (charge : α → Eval p) (realCharge : α → ℝ)
    (fits : ∀ item, (charge item).Fits (realCharge item)) :
    (signedReconstructionFold incidences incoming charge).Fits
      (incidences.foldl (fun total item =>
        if incoming item then total - realCharge item else total + realCharge item) 0) := by
  let native : Eval p → α → Eval p := fun acc item =>
    if incoming item then acc - charge item else acc + charge item
  let real : ℝ → α → ℝ := fun acc item =>
    if incoming item then acc - realCharge item else acc + realCharge item
  have lift (todo : List α) (a : Eval p) (b : ℝ) (start : a.Fits b) :
      (todo.foldl native a).Fits (todo.foldl real b) := by
    induction todo generalizing a b with
    | nil => exact start
    | cons hd tl ih =>
        rw [List.foldl_cons, List.foldl_cons]
        apply ih
        cases h : incoming hd
        · simpa only [native, real, h, Bool.false_eq_true, ite_false] using Eval.fitsAdd start (fits hd)
        · simpa only [native, real, h, ite_true] using Eval.fitsSub start (fits hd)
  unfold signedReconstructionFold
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact lift incidences.toList 0 0 (budgetZeroFits p)

private def resolveCellBounds (p : Nat) (budget unbudgeted : Eval p) :
    Option (E1.Interval.Dyadic × E1.Interval.Dyadic × E1.Interval.Dyadic) := do
  let a ← budget.result.toOption
  let r ← unbudgeted.result.toOption
  let b ← (unbudgeted - budget).result.toOption
  return (a, r, b)

/-- A successful residual enclosure with a nonpositive upper endpoint
implies the signed bound on the same decoded states and transfer sum. -/
theorem reconstructionResolvedBound_sound {p : Nat} {budget unbudgeted : Eval p}
    {allowance residue : ℝ} {a r b : E1.Interval.Dyadic}
    (allowanceFits : budget.Fits allowance) (residueFits : unbudgeted.Fits residue)
    (resolved : resolveCellBounds p budget unbudgeted = some (a, r, b))
    (nonpositive : b.hi ≤ 0) : residue ≤ allowance := by
  have enclosure := Eval.fitsSub residueFits allowanceFits
  have result : (unbudgeted - budget).result = .ok b := by
    unfold resolveCellBounds at resolved
    cases ea : budget.result <;> cases er : unbudgeted.result <;>
      cases eb : (unbudgeted - budget).result <;>
      simp_all [Except.toOption]
  rw [Eval.Fits, result] at enclosure
  change _ ∧ residue - allowance ≤ (b.hi : ℝ) at enclosure
  have upper : (b.hi : ℝ) ≤ 0 := by exact_mod_cast nonpositive
  linarith only [enclosure.2, upper]

private def searchReconstructionResidual (row : ReconstructionCellCheck)
    (boundsAt : (p : Nat) → Eval p × Eval p) (last : ReconstructionCellCheck) :
    List Nat → ReconstructionCellCheck
  | [] => last
  | p :: further =>
    let (budget, unbudgeted) := boundsAt p
    match resolveCellBounds p budget unbudgeted with
    | none => searchReconstructionResidual row boundsAt { row with reason := last.reason, precision := some p } further
    | some (a, r, b) =>
      let current := { row with
        precision := some p
        budget := some a
        unbudgeted := some r
        residual := some b }
      if b.hi ≤ 0 then current
      else if 0 < b.lo then { current with reason := some "entropy-budget-exceeded" }
      else searchReconstructionResidual row boundsAt { current with reason := last.reason } further

/-- At every precision, the comparator checks both terms against the
same real budget and residual. An exhausted ladder cannot certify them. -/
theorem reconstructionResidualSearch_sound (row last : ReconstructionCellCheck)
    (boundsAt : (p : Nat) → Eval p × Eval p) (precisions : List Nat) {allowance residue : ℝ}
    (allowanceFits : ∀ p, (boundsAt p).1.Fits allowance)
    (residueFits : ∀ p, (boundsAt p).2.Fits residue)
    (lastRefusal : last.reason ≠ none)
    (accepted : (searchReconstructionResidual row boundsAt last precisions).reason = none) :
    residue ≤ allowance := by
  induction precisions generalizing last with
  | nil => exact False.elim (lastRefusal accepted)
  | cons p tail ih =>
    cases hbounds : boundsAt p with
    | mk budget unbudgeted =>
      simp only [searchReconstructionResidual, hbounds] at accepted
      split at accepted
      · exact ih _ (by exact lastRefusal) accepted
      · rename_i a r b checked
        split at accepted
        · have ha := allowanceFits p
          have hr := residueFits p
          rw [hbounds] at ha hr
          exact reconstructionResolvedBound_sound ha hr checked ‹_›
        · split at accepted
          · cases accepted
          · exact ih _ (by exact lastRefusal) accepted

/-- The constant reconstruction and unchanged decoded state have zero
allowance and zero residual when every oriented entropy incidence vanishes. -/
theorem reconstructionSameRecord_sound {n : Nat} (data : ReconstructionBudgetInput n)
    (gamma scale : ℚ) (after : CartesianEuler.State ℚ) (outgoing : ℝ)
    (same : after = data.mean) (constant : data.samples = Vector.replicate n data.mean)
    (zero : outgoing = 0) :
    Multidimensional.physicalEulerEntropy gamma (EulerFace.castState after.get) -
      Multidimensional.physicalEulerEntropy gamma (EulerFace.castState data.mean.get) +
        (scale : ℝ)*outgoing =
      reconstructionAllowance gamma (EulerFace.castState data.mean.get)
        (fun j : Fin n => (data.weights[j] : ℝ)) (fun j => EulerFace.castState data.samples[j].get) := by
  simp [same, constant, zero, reconstructionAllowance_constant]

private abbrev DecodedBlendIncidence (c : PhysicalConfig) :=
  BlendFace c × Bool × CartesianEuler.State ℚ

private def decodeBlendIncidence {c : PhysicalConfig} (transfer : BlendFace c → NativeState)
    (entry : BlendIncidence c) : Except FaceFailure (DecodedBlendIncidence c × NativeState) := do
  let native := transfer entry.1
  let value ← CartesianEuler.pack <$> exactState native
  return ((entry.1, entry.2, value), native)

private theorem decodedIncidences_erase {c : PhysicalConfig} (rows : Array (BlendIncidence c))
    (transfer : BlendFace c → NativeState) :
    (rows.mapM (decodeBlendIncidence transfer)).map (·.map Prod.fst) =
      rows.mapM (fun (face, incoming) => do
        let value ← CartesianEuler.pack <$> exactState (transfer face)
        return (face, incoming, value)) := by
  simp only [Array.mapM_eq_mapM_toList]
  generalize rows.toList = entries
  induction entries with
  | nil => simp [Functor.map, Except.map, Pure.pure, Except.pure]
  | cons entry entries ih =>
    obtain ⟨face, incoming⟩ := entry
    cases checked : exactState (transfer face) with
    | error problem =>
      simp [List.mapM_cons, decodeBlendIncidence, checked, Functor.map, Except.map, Bind.bind, Except.bind]
    | ok value =>
      cases rest : entries.mapM (decodeBlendIncidence transfer) with
      | error problem =>
        simp only [Functor.map, Except.map, rest] at ih
        cases rhs : entries.mapM (fun (face, incoming) => do
            let value ← CartesianEuler.pack <$> exactState (transfer face)
            return (face, incoming, value)) <;>
          simp_all [List.mapM_cons, decodeBlendIncidence, Functor.map, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure]
      | ok words =>
        cases rhs : entries.mapM (fun (face, incoming) => do
            let value ← CartesianEuler.pack <$> exactState (transfer face)
            return (face, incoming, value)) <;>
          simp_all [List.mapM_cons, decodeBlendIncidence, Functor.map, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure]

private def reconstructionIncidences {c : PhysicalConfig} (rows : Array (BlendIncidence c))
    (transfer : BlendFace c → NativeState) (record : Bool) :
    Except FaceFailure (Array (DecodedBlendIncidence c) × Option (Array NativeState)) := do
  if record then
    let decoded ← rows.mapM (decodeBlendIncidence transfer)
    return (decoded.map Prod.fst, some (decoded.map Prod.snd))
  else
    let decoded ← rows.mapM fun (face, incoming) => do
      let value ← CartesianEuler.pack <$> exactState (transfer face)
      return (face, incoming, value)
    return (decoded, none)

private def compareReconstructionResidual {c : PhysicalConfig} {n : Nat}
    (base : LocalBlendBase c) (data : ReconstructionBudgetInput n)
    (entropy : (p : Nat) → BlendFace c → CartesianEuler.State ℚ → Eval p)
    (zeroOutgoing : CartesianEuler.State ℚ → Array (DecodedBlendIncidence c) → Bool)
    (cell : Fin c.mesh.cells) (exact : CartesianEuler.State ℚ)
    (incident : Array (DecodedBlendIncidence c)) (row : ReconstructionCellCheck) :
    Except FaceFailure ReconstructionCellCheck := do
  if exact == data.mean && data.samples == Vector.replicate n data.mean &&
      zeroOutgoing data.mean incident then
    let .ok zero := round 160 0 0 | throw { reason := "interval-inconclusive-entropy-budget" }
    return { row with budget := some zero, unbudgeted := some zero, residual := some zero,
                      identity := some "same-entropy-record" }
  let boundsAt (p : Nat) : Eval p × Eval p :=
    let outgoing := signedReconstructionFold incident (fun (_, incoming, _) => incoming)
      (fun (face, _, transfer) => entropy p face transfer)
    let unbudgeted := reconstructionUnbudgeted p c.gammaExact (base.step / c.mesh.exact.volume[cell])
      data.mean exact outgoing
    ((data.evaluate c.gammaExact p).budget, unbudgeted)
  return searchReconstructionResidual row boundsAt
    { row with reason := some "interval-inconclusive-entropy-budget" } [160, 320, 640, 1024]

private def attachReconstructionWords (comparison : Except FaceFailure ReconstructionCellCheck)
    (applied : Option (Array NativeState)) :
    Except FaceFailure (ReconstructionCellCheck × Option (Array NativeState)) :=
  comparison.map fun row => (row, if row.reason.isSome then applied else none)

private def checkReconstructionBlendCellUsing {c : PhysicalConfig} {n : Nat}
    (base : LocalBlendBase c) (data : ReconstructionBudgetInput n)
    (transfer : BlendFace c → NativeState)
    (entropy : (p : Nat) → BlendFace c → CartesianEuler.State ℚ → Eval p)
    (zeroOutgoing : CartesianEuler.State ℚ → Array (BlendFace c × Bool × CartesianEuler.State ℚ) → Bool)
    (cell : Fin c.mesh.cells) (record : Bool) : Except FaceFailure (ReconstructionCellCheck × Option (Array NativeState)) := do
  let next := localBlendState base transfer cell
  let exact ← CartesianEuler.pack <$> exactState next
  let rho := exact[0]
  let pressure := Mesh2D.Euler.pressure c.gammaExact exact.get
  let row : ReconstructionCellCheck := ⟨next, rho, pressure, none, none, none, none, none, none⟩
  unless admissibleQ c.gammaExact exact.get && admissibleFloat c.gamma next do
    return ({ row with reason := some "inadmissible-blended-update" }, none)
  let (incident, applied) ← reconstructionIncidences base.rows[cell] transfer record
  attachReconstructionWords (compareReconstructionResidual base data entropy zeroOutgoing cell exact incident row) applied

/-- A certified low endpoint spends no reconstruction allowance. Any
nonzero incident proposal checks the actual FE words and the signed ledger. -/
def checkReconstructionBlendCell {c : PhysicalConfig} {n : Nat}
    (base : LocalBlendBase c) (data : ReconstructionBudgetInput n)
    (transfer : BlendFace c → NativeState)
    (entropy : (p : Nat) → BlendFace c → CartesianEuler.State ℚ → Eval p)
    (zeroOutgoing : CartesianEuler.State ℚ → Array (BlendFace c × Bool × CartesianEuler.State ℚ) → Bool)
    (cell : Fin c.mesh.cells) : Except FaceFailure ReconstructionCellCheck :=
  (checkReconstructionBlendCellUsing base data transfer entropy zeroOutgoing cell false).map Prod.fst

/-- On a checked refusal retain the applied words from the existing incidence decode. -/
def checkReconstructionBlendCellRecorded {c : PhysicalConfig} {n : Nat}
    (base : LocalBlendBase c) (data : ReconstructionBudgetInput n)
    (transfer : BlendFace c → NativeState)
    (entropy : (p : Nat) → BlendFace c → CartesianEuler.State ℚ → Eval p)
    (zeroOutgoing : CartesianEuler.State ℚ → Array (BlendFace c × Bool × CartesianEuler.State ℚ) → Bool)
    (cell : Fin c.mesh.cells) : Except FaceFailure (ReconstructionCellCheck × Option (Array NativeState)) :=
  checkReconstructionBlendCellUsing base data transfer entropy zeroOutgoing cell true

/-- The extra raw words do not change any decision or its selected interval. -/
theorem checkReconstructionBlendCell_recorded_erases {c : PhysicalConfig} {n : Nat}
    (base : LocalBlendBase c) (data : ReconstructionBudgetInput n)
    (transfer : BlendFace c → NativeState)
    (entropy : (p : Nat) → BlendFace c → CartesianEuler.State ℚ → Eval p)
    (zeroOutgoing : CartesianEuler.State ℚ → Array (BlendFace c × Bool × CartesianEuler.State ℚ) → Bool)
    (cell : Fin c.mesh.cells) :
    (checkReconstructionBlendCellRecorded base data transfer entropy zeroOutgoing cell).map Prod.fst =
      checkReconstructionBlendCell base data transfer entropy zeroOutgoing cell := by
  have erased := decodedIncidences_erase base.rows[cell] transfer
  unfold checkReconstructionBlendCellRecorded checkReconstructionBlendCell checkReconstructionBlendCellUsing
  simp only [reconstructionIncidences, Bool.false_eq_true, ↓reduceIte]
  rw [← erased]
  cases hUpdate : exactState (localBlendState base transfer cell) with
  | error problem => simp [Functor.map, Except.map, Bind.bind, Except.bind]
  | ok exact =>
    by_cases admitted : (admissibleQ c.gammaExact (CartesianEuler.pack exact).get &&
        admissibleFloat c.gamma (localBlendState base transfer cell)) = true
    · simp only [Functor.map, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure,
        admitted, ↓reduceIte]
      cases base.rows[cell].mapM (decodeBlendIncidence transfer) with
      | error problem => rfl
      | ok words =>
        let state := CartesianEuler.pack exact
        let seed : ReconstructionCellCheck := ⟨localBlendState base transfer cell, state[0],
          Mesh2D.Euler.pressure c.gammaExact state.get, none, none, none, none, none, none⟩
        cases status : compareReconstructionResidual base data entropy zeroOutgoing cell state
            (words.map Prod.fst) seed with
        | error problem =>
          dsimp only [state, seed] at status
          simp [status, attachReconstructionWords, Except.map]
        | ok row =>
          dsimp only [state, seed] at status
          simp [status, attachReconstructionWords, Except.map]
    · simp [admitted, Functor.map, Except.map, Bind.bind, Except.bind]

/-- A successful cell receipt bounds the residual on the decoded update
and the actual signed incidence list. The endpoint provider supplies
a sound interpretation of each flux and exact-zero predicate. -/
theorem checkReconstructionBlendCell_sound {c : PhysicalConfig} {n : Nat}
    (base : LocalBlendBase c) (data : ReconstructionBudgetInput n)
    (transfer : BlendFace c → NativeState)
    (entropy : (p : Nat) → BlendFace c → CartesianEuler.State ℚ → Eval p)
    (zeroOutgoing : CartesianEuler.State ℚ → Array (BlendFace c × Bool × CartesianEuler.State ℚ) → Bool)
    (realTransfer : BlendFace c → CartesianEuler.State ℚ → ℝ)
    (cell : Fin c.mesh.cells)
    (decoded : Mesh2D.Euler.State ℚ)
    (incident : Array (BlendFace c × Bool × CartesianEuler.State ℚ))
    (updateDecoded : exactState (localBlendState base transfer cell) = .ok decoded)
    (incidencesDecoded : base.rows[cell].mapM (fun (face, incoming) => do
      let value ← CartesianEuler.pack <$> exactState (transfer face)
      return (face, incoming, value)) = .ok incident)
    (normalized : ∑ j : Fin n, (data.weights[j] : ℝ) = 1)
    (fluxFits : ∀ p f t, (entropy p f t).Fits (realTransfer f t))
    (zeroSound : ∀ mean items, zeroOutgoing mean items = true →
      items.foldl (fun (sum : ℝ) (face, incoming, state) =>
        if incoming then sum - realTransfer face state else sum + realTransfer face state) 0 = 0)
    (receipt : ReconstructionCellCheck)
    (successful : checkReconstructionBlendCell base data transfer entropy zeroOutgoing cell = .ok receipt)
    (accepted : receipt.reason = none) :
    let outgoing := incident.foldl (fun (sum : ℝ) (face, incoming, state) =>
      if incoming then sum - realTransfer face state else sum + realTransfer face state) 0
    let residue := Multidimensional.physicalEulerEntropy c.gammaExact (EulerFace.castState decoded) -
      Multidimensional.physicalEulerEntropy c.gammaExact (EulerFace.castState data.mean.get) +
        ((base.step / c.mesh.exact.volume[cell] : ℚ) : ℝ) * outgoing
    residue ≤ reconstructionAllowance c.gammaExact (EulerFace.castState data.mean.get)
      (fun j : Fin n => (data.weights[j] : ℝ)) (fun j => EulerFace.castState data.samples[j].get) := by
  dsimp only
  unfold checkReconstructionBlendCell checkReconstructionBlendCellUsing at successful
  dsimp only at successful
  rw [updateDecoded] at successful
  by_cases admitted : (admissibleQ c.gammaExact (CartesianEuler.pack decoded).get &&
      admissibleFloat c.gamma (localBlendState base transfer cell)) = true
  · simp only [reconstructionIncidences, Bool.false_eq_true, ↓reduceIte] at successful
    rw [incidencesDecoded] at successful
    simp only [Functor.map, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure,
      admitted, ↓reduceIte] at successful
    let state := CartesianEuler.pack decoded
    let seed : ReconstructionCellCheck := ⟨localBlendState base transfer cell, state[0],
      Mesh2D.Euler.pressure c.gammaExact state.get, none, none, none, none, none, none⟩
    have compared : compareReconstructionResidual base data entropy zeroOutgoing cell state incident seed =
        .ok receipt := by
      cases status : compareReconstructionResidual base data entropy zeroOutgoing cell state incident seed with
      | error problem =>
        dsimp only [state, seed] at status
        simp [status, attachReconstructionWords, Except.map] at successful
      | ok row =>
        dsimp only [state, seed] at status
        simpa [status, attachReconstructionWords, Except.map] using successful
    unfold compareReconstructionResidual at compared
    split at compared
    · rename_i same
      simp only [Bool.and_eq_true, beq_iff_eq] at same
      obtain ⟨⟨exact, raw⟩, z⟩ := same
      rw [zeroSound data.mean incident z]
      exact le_of_eq (reconstructionSameRecord_sound data c.gammaExact _ (CartesianEuler.pack decoded) 0 exact raw rfl)
    · change Except.ok _ = Except.ok receipt at compared
      have checked := congrArg ReconstructionCellCheck.reason (Except.ok.inj compared)
      rw [accepted] at checked
      apply reconstructionResidualSearch_sound _ _ _ _
        (fun p => data.evaluate_sound c.gammaExact p normalized) _ (by simp) checked
      intro p
      exact reconstructionUnbudgeted_sound p c.gammaExact _ data.mean (CartesianEuler.pack decoded) _
        (signedReconstructionFold_sound incident (fun it => it.2.1)
          (fun it => entropy p it.1 it.2.2) (fun it => realTransfer it.1 it.2.2) (fun it => fluxFits p it.1 it.2.2))
  · simp only [Functor.map, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure,
      admitted] at successful
    have reason := congrArg ReconstructionCellCheck.reason (Except.ok.inj successful)
    simp [accepted] at reason

theorem checkReconstructionBlendCell_admissible {c : PhysicalConfig} {n : Nat}
    (base : LocalBlendBase c) (data : ReconstructionBudgetInput n) (transfer : BlendFace c → NativeState)
    (entropy : (p : Nat) → BlendFace c → CartesianEuler.State ℚ → E1.Interval.Eval p)
    (zeroOutgoing : CartesianEuler.State ℚ → Array (BlendFace c × Bool × CartesianEuler.State ℚ) → Bool)
    (cell : Fin c.mesh.cells) (decoded : Mesh2D.Euler.State ℚ)
    (updateDecoded : exactState (localBlendState base transfer cell) = .ok decoded)
    (receipt : ReconstructionCellCheck)
    (success : checkReconstructionBlendCell base data transfer entropy zeroOutgoing cell = .ok receipt)
    (accepted : receipt.reason = none) :
    EulerFace.castState decoded ∈ Blocks.euler2DDomain (c.gammaExact : ℝ) := by
  apply admissibleQ_real
  unfold checkReconstructionBlendCell checkReconstructionBlendCellUsing at success
  dsimp only at success
  rw [updateDecoded] at success
  by_cases admitted : (admissibleQ c.gammaExact (CartesianEuler.pack decoded).get &&
      admissibleFloat c.gamma (localBlendState base transfer cell)) = true
  · simp only [Bool.and_eq_true] at admitted
    exact admitted.1
  · simp only [Functor.map, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure,
      admitted] at success
    have reason := congrArg ReconstructionCellCheck.reason (Except.ok.inj success)
    simp [accepted] at reason

end CFDLean.Exec.FV.Contracts.EulerHO
