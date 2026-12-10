import CFDLean.Exec.E1.EulerInterval

/-! E1E specialization of the word-bound trajectory checker to three conserved Euler components. -/

namespace CFDLean.Exec.E1.Interval

open CFDLean.Exec.FV1D

def packEuler {α : Type} (cells : Array (EulerState α)) : Array α :=
  Array.ofFn fun i : Fin (cells.size * 3) =>
    (cells[i.val / 3]'(by omega)) ⟨i.val % 3, by omega⟩

def unpackEuler {α : Type} (words : Array α) : Array (EulerState α) :=
  Array.ofFn fun i : Fin (words.size / 3) => fun c => words[i.val * 3 + c.val]'(by omega)

@[simp] theorem size_packEuler {α : Type} (cells : Array (EulerState α)) :
    (packEuler cells).size = cells.size * 3 := Array.size_ofFn

@[simp] theorem size_unpackEuler {α : Type} (words : Array α) :
    (unpackEuler words).size = words.size / 3 := Array.size_ofFn

private theorem get_packed {α : Type} (cells : Array (EulerState α))
    (i : Nat) (hi : i < (packEuler cells).size) :
    (packEuler cells)[i] =
      (cells[i / 3]'(by
        have h : i < cells.size * 3 := by simpa using hi
        omega)) ⟨i % 3, by omega⟩ := by
  unfold packEuler at hi ⊢
  simp only [Array.getElem_ofFn]

private theorem get_unpacked {α : Type} (words : Array α)
    (i : Nat) (hi : i < (unpackEuler words).size) (c : Fin 3) :
    (unpackEuler words)[i] c =
      words[i * 3 + c.val]'(by
        have h : i < words.size / 3 := by simpa using hi
        omega) := by
  unfold unpackEuler at hi ⊢
  simp only [Array.getElem_ofFn]

theorem unpackEuler_packEuler {α : Type} (cells : Array (EulerState α)) :
    unpackEuler (packEuler cells) = cells := by
  apply Array.ext
  · simp
  intro i hi _
  funext c
  rw [get_unpacked, get_packed]
  have hdiv : (i * 3 + c.val) / 3 = i := by omega
  have hmod : (⟨(i * 3 + c.val) % 3, by omega⟩ : Fin 3) = c := by
    apply Fin.ext
    change (i * 3 + c.val) % 3 = c.val
    omega
  rw [hmod]
  have hidx : (⟨(i * 3 + c.val) / 3, by omega⟩ : Fin cells.size) = ⟨i, by omega⟩ := Fin.ext hdiv
  exact congrArg (fun j : Fin cells.size => cells[j] c) hidx

theorem packEuler_unpackEuler {α : Type} (words : Array α) (h : words.size % 3 = 0) :
    packEuler (unpackEuler words) = words := by
  apply Array.ext
  · simp only [size_packEuler, size_unpackEuler]
    omega
  intro i hi _
  rw [get_packed, get_unpacked]
  have hindex : i / 3 * 3 + i % 3 = i := by omega
  simp only [hindex]

private theorem pack_fits {p : Nat} {xs : Array (EulerState (Eval p))} {ys : Array (EulerState ℝ)}
    (h : ArrayRel EulerFits xs ys) : EvalArray (packEuler xs) (packEuler ys) := by
  refine ⟨by simp [h.size_eq], ?_⟩
  intro i hi hj
  rw [get_packed, get_packed]
  have hi' : i < xs.size * 3 := by simpa using hi
  have hj' : i < ys.size * 3 := by simpa using hj
  exact h.cell (i / 3) (by omega) (by omega) ⟨i % 3, by omega⟩

private theorem unpack_fits {p : Nat} {xs : Array (Eval p)} {ys : Array ℝ}
    (h : EvalArray xs ys) : ArrayRel EulerFits (unpackEuler xs) (unpackEuler ys) := by
  refine ⟨by simp [h.size_eq], ?_⟩
  intro i hi hj c
  rw [get_unpacked, get_unpacked]
  have hi' : i < xs.size / 3 := by simpa using hi
  have hj' : i < ys.size / 3 := by simpa using hj
  exact h.cell (i * 3 + c.val) (by omega) (by omega)

def eulerPrecision : Nat := 80

structure EulerParameters (α : Type) where
  dx : α
  gamma : α
  cfl : α
  cflMax : α

private def intervalEulerStep (method : Method) (dx gamma dt : ℚ) (box : Array Dyadic) :
    Except Failure (Array Dyadic) := do
  let x ← singleton dx
  let g ← singleton gamma
  let t ← singleton dt
  let result ← auditedEulerStep method (Eval.mk (p := eulerPrecision) (.ok x)) ⟨.ok g⟩ ⟨.ok t⟩
    (unpackEuler (box.map (fun d => Eval.mk (.ok d))))
  collect (packEuler result)

noncomputable def eulerExact (method : Method) (dx gamma dt : ℚ) (state : Array ℝ) : Array ℝ :=
  packEuler (eulerStep .firstOrder method.eulerIntegrator (.uniform (dx : ℝ))
    (gamma : ℝ) Real.sqrt (fun _ => true) (dt : ℝ) (unpackEuler state))

def eulerAdapter (method : Method) (native : EulerParameters Float) (exact : EulerParameters ℚ) : Adapter where
  native dt state := packEuler (eulerStep .firstOrder method.eulerIntegrator (.uniform native.dx)
    native.gamma Float.sqrt (fun _ => true) dt (unpackEuler state))
  enclose := intervalEulerStep method exact.dx exact.gamma

private theorem singleton_fits {p : Nat} {q : ℚ} {d : Dyadic} (h : singleton q = .ok d) :
    (Eval.mk (p := p) (.ok d)).Fits (q : ℝ) := h ▸ singleton_encloses q

private theorem collectEulerEnclosure_sound (dx gamma dt : ℚ)
    (audit : Eval eulerPrecision → Eval eulerPrecision → Eval eulerPrecision →
      Array (EulerState (Eval eulerPrecision)) → Except Failure (Array (EulerState (Eval eulerPrecision))))
    (reference : Array (EulerState ℝ) → Array (EulerState ℝ))
    (sound : ∀ {x g t : Eval eulerPrecision} {u out : Array (EulerState (Eval eulerPrecision))}
      {v : Array (EulerState ℝ)}, x.Fits (dx : ℝ) → g.Fits (gamma : ℝ) → t.Fits (dt : ℝ) →
      ArrayRel EulerFits u v → audit x g t u = .ok out → ArrayRel EulerFits out (reference v))
    {box : Array Dyadic} {state : Array ℝ} {next : Array Dyadic}
    (contained : Enclosed box state)
    (success : (do
      let x ← singleton dx
      let g ← singleton gamma
      let t ← singleton dt
      let result ← audit ⟨.ok x⟩ ⟨.ok g⟩ ⟨.ok t⟩
        (unpackEuler (box.map (fun d => Eval.mk (.ok d))))
      collect (packEuler result)) = .ok next) :
    Enclosed next (packEuler (reference (unpackEuler state))) := by
  cases hdx : singleton dx with
  | error e => simp [hdx, bind, Except.bind] at success
  | ok x =>
    cases hg : singleton gamma with
    | error e => simp [hdx, hg, bind, Except.bind] at success
    | ok g =>
      cases hdt : singleton dt with
      | error e => simp [hdx, hg, hdt, bind, Except.bind] at success
      | ok t =>
        simp only [hdx, hg, hdt, bind, Except.bind] at success
        let input := unpackEuler (box.map (fun d => Eval.mk (p := eulerPrecision) (.ok d)))
        cases hstep : audit ⟨.ok x⟩ ⟨.ok g⟩ ⟨.ok t⟩ input with
        | error e => simp [input] at hstep; simp [hstep] at success
        | ok out =>
          have hs : EvalArray (box.map (fun d => Eval.mk (p := eulerPrecision) (.ok d))) state :=
            ⟨by simpa using contained.size_eq, fun i h₁ h₂ => by
              simpa [Eval.Fits, Encloses] using contained.cell i (by simpa using h₁) h₂⟩
          apply collect_sound (pack_fits (sound
            (singleton_fits hdx) (singleton_fits hg) (singleton_fits hdt) (unpack_fits hs) hstep))
          simp [input] at hstep
          simpa [hstep] using success

theorem eulerAdapter_sound (method : Method) (native : EulerParameters Float) (exact : EulerParameters ℚ) :
    AdapterSound (eulerAdapter method native exact) (eulerExact method exact.dx exact.gamma) := by
  intro dt box state next contained success
  exact collectEulerEnclosure_sound exact.dx exact.gamma dt (auditedEulerStep method)
    (fun u => eulerStep .firstOrder method.eulerIntegrator (.uniform (exact.dx : ℝ))
      (exact.gamma : ℝ) Real.sqrt (fun _ => true) (dt : ℝ) u)
    auditedEulerStep_fits contained success

private def decodeEulerParameters (params : EulerParameters Float) : Except Failure (EulerParameters ℚ) := do
  let dx ← decode params.dx
  let gamma ← decode params.gamma
  let cfl ← decode params.cfl
  let cflMax ← decode params.cflMax
  -- The planner inputs are bound exactly even though only each recorded dt enters the step.
  let _ ← singleton cfl
  let _ ← singleton cflMax
  if eulerMargin ≤ dx ∧ 1 < gamma ∧ 0 < cfl ∧ cfl ≤ cflMax then
    pure ⟨dx, gamma, cfl, cflMax⟩
  else throw .invalidParameters

private theorem decodeEulerParameters_sound {native : EulerParameters Float} {exact : EulerParameters ℚ}
    (h : decodeEulerParameters native = .ok exact) :
    E1.value native.dx = some exact.dx ∧ E1.value native.gamma = some exact.gamma ∧
      E1.value native.cfl = some exact.cfl ∧ E1.value native.cflMax = some exact.cflMax ∧
      eulerMargin ≤ exact.dx ∧ 1 < exact.gamma ∧ 0 < exact.cfl ∧ exact.cfl ≤ exact.cflMax := by
  unfold decodeEulerParameters at h
  cases hd : decode native.dx with
  | error e => simp [hd, bind, Except.bind] at h
  | ok dx =>
    cases hg : decode native.gamma with
    | error e => simp [hd, hg, bind, Except.bind] at h
    | ok gamma =>
      cases hc : decode native.cfl with
      | error e => simp [hd, hg, hc, bind, Except.bind] at h
      | ok cfl =>
        cases hm : decode native.cflMax with
        | error e => simp [hd, hg, hc, hm, bind, Except.bind] at h
        | ok cflMax =>
          cases hs : singleton cfl with
          | error e => simp [hd, hg, hc, hm, hs, bind, Except.bind] at h
          | ok _ =>
            cases ht : singleton cflMax with
            | error e => simp [hd, hg, hc, hm, hs, ht, bind, Except.bind] at h
            | ok _ =>
              simp only [hd, hg, hc, hm, hs, ht, bind, Except.bind] at h
              split at h
              next valid =>
                cases h
                exact ⟨decode_sound hd, decode_sound hg, decode_sound hc, decode_sound hm, valid⟩
              · contradiction

private def eulerCoefficientWordsMatch (method : Method) : Bool :=
  (1 : Float).toBits == 0x3ff0000000000000 &&
  (Scalar.two : Float).toBits == 0x4000000000000000 &&
  (Scalar.half : Float).toBits == 0x3fe0000000000000 &&
  (method == .forwardEuler || E1.SSPRK3.kernelCoefficientWords == E1.SSPRK3.coefficientWords)

private def eulerSetup (method : Method) (params : EulerParameters Float) (size : Nat) :
    Except Rejection (EulerParameters ℚ) := do
  if size % 3 ≠ 0 then throw ⟨.shape, 0⟩
  if size = 0 ∨ size > 3072 then throw ⟨.resourceLimit, 0⟩
  if !eulerCoefficientWordsMatch method then throw ⟨.wordBinding, 0⟩
  (decodeEulerParameters params).mapError fun e => ⟨e, 0⟩

def checkEuler (method : Method) (count : Nat) (limits : Limits) (params : EulerParameters Float)
    (initial : Array Float) (steps : Array Step) : Except Rejection (List Summary) := do
  let exact ← eulerSetup method params initial.size
  check (eulerAdapter method params exact) eulerPrecision count limits initial steps

private theorem checkWithEulerSetup_sound {method : Method} {count : Nat} {limits : Limits}
    {params : EulerParameters Float} {initial : Array Float} {steps : Array Step} {reports : List Summary}
    (adapter : EulerParameters ℚ → Adapter)
    (reference : EulerParameters ℚ → ℚ → Array ℝ → Array ℝ)
    (sound : ∀ exact, AdapterSound (adapter exact) (reference exact))
    (h : (do
      let exact ← eulerSetup method params initial.size
      check (adapter exact) eulerPrecision count limits initial steps) = .ok reports) :
    ∃ (exact : EulerParameters ℚ) (initialState : Array ℝ) (box : Array Dyadic) (rest : List Summary),
      E1.value params.dx = some exact.dx ∧ E1.value params.gamma = some exact.gamma ∧
      E1.value params.cfl = some exact.cfl ∧ E1.value params.cflMax = some exact.cflMax ∧
      eulerMargin ≤ exact.dx ∧ 1 < exact.gamma ∧ 0 < exact.cfl ∧ exact.cfl ≤ exact.cflMax ∧
      ArrayRel (fun w r => ∃ q : ℚ, E1.value w = some q ∧ (q : ℝ) = r) initial initialState ∧
      Enclosed box initialState ∧ (∀ i (hi : i < box.size), box[i].lo = box[i].hi) ∧
      reports = ⟨0, 0⟩ :: rest ∧
      TraceSound (adapter exact) (reference exact)
        limits initial initialState box steps.toList rest := by
  cases he : eulerSetup method params initial.size with
  | error e => simp [he, bind, Except.bind] at h
  | ok exact =>
    have accepted : check (adapter exact) eulerPrecision count limits initial steps =
        .ok reports := by simpa [checkEuler, he, bind, Except.bind] using h
    obtain ⟨initialState, box, rest, hi, hb, hs, hr, ht⟩ :=
      check_sound (sound exact) accepted
    have decoded : decodeEulerParameters params = .ok exact := by
      unfold eulerSetup at he
      simp only [bind, Except.bind] at he
      split at he <;> try contradiction
      split at he <;> try contradiction
      split at he <;> try contradiction
      cases hd : decodeEulerParameters params <;> simp [hd, Except.mapError] at he ⊢
      exact he
    obtain ⟨hdx, hg, hcfl, hmax, hd, hg', hc, hm⟩ := decodeEulerParameters_sound decoded
    exact ⟨exact, initialState, box, rest, hdx, hg, hcfl, hmax, hd, hg', hc, hm, hi, hb, hs, hr, ht⟩

theorem checkEuler_sound {method : Method} {count : Nat} {limits : Limits} {params : EulerParameters Float}
    {initial : Array Float} {steps : Array Step} {reports : List Summary}
    (h : checkEuler method count limits params initial steps = .ok reports) :
    ∃ (exact : EulerParameters ℚ) (initialState : Array ℝ) (box : Array Dyadic) (rest : List Summary),
      E1.value params.dx = some exact.dx ∧ E1.value params.gamma = some exact.gamma ∧
      E1.value params.cfl = some exact.cfl ∧ E1.value params.cflMax = some exact.cflMax ∧
      eulerMargin ≤ exact.dx ∧ 1 < exact.gamma ∧ 0 < exact.cfl ∧ exact.cfl ≤ exact.cflMax ∧
      ArrayRel (fun w r => ∃ q : ℚ, E1.value w = some q ∧ (q : ℝ) = r) initial initialState ∧
      Enclosed box initialState ∧ (∀ i (hi : i < box.size), box[i].lo = box[i].hi) ∧
      reports = ⟨0, 0⟩ :: rest ∧
      TraceSound (eulerAdapter method params exact) (eulerExact method exact.dx exact.gamma)
        limits initial initialState box steps.toList rest := by
  exact checkWithEulerSetup_sound (eulerAdapter method params)
    (fun exact => eulerExact method exact.dx exact.gamma) (eulerAdapter_sound method params) h

def eulerScopeReason (isEuler : Bool) (r : ReconstructionOption Float)
    (mesh : MeshOption Float) (method : TimeIntegrator) : Option String :=
  if !isEuler then some "requires-euler-model"
  else match mesh with
    | .explicit _ => some "requires-uniform-mesh"
    | .uniform _ => match r with
      | .muscl _ | .wenoJS5 _ => some "requires-first-order-reconstruction"
      | .firstOrder => match method with
        | .ssprk2 => some "requires-fe-or-ssprk3"
        | .forwardEuler | .ssprk3 => none

theorem eulerScopeReason_none_iff {isEuler : Bool} {r : ReconstructionOption Float}
    {mesh : MeshOption Float} {method : TimeIntegrator} :
    eulerScopeReason isEuler r mesh method = none ↔
      isEuler = true ∧ r = .firstOrder ∧ (∃ dx, mesh = .uniform dx) ∧
        (method = .forwardEuler ∨ method = .ssprk3) := by
  cases isEuler <;> cases r <;> cases mesh <;> cases method <;> simp [eulerScopeReason]

private def sharedIntervalEulerStep (method : Method) (dx gamma dt : ℚ) (box : Array Dyadic) :
    Except Failure (Array Dyadic) := do
  let x ← singleton dx
  let g ← singleton gamma
  let t ← singleton dt
  let result ← sharedAuditedEulerStep method (Eval.mk (p := eulerPrecision) (.ok x)) ⟨.ok g⟩ ⟨.ok t⟩
    (unpackEuler (box.map (fun d => Eval.mk (.ok d))))
  collect (packEuler result)

def sharedEulerAdapter (method : Method) (native : EulerParameters Float) (exact : EulerParameters ℚ) : Adapter where
  native dt state := packEuler (sharedEulerStep method native.dx native.gamma Float.sqrt dt (unpackEuler state))
  enclose := sharedIntervalEulerStep method exact.dx exact.gamma

noncomputable def sharedEulerExact (method : Method) (dx gamma dt : ℚ) (state : Array ℝ) : Array ℝ :=
  packEuler (sharedEulerStep method (dx : ℝ) (gamma : ℝ) Real.sqrt (dt : ℝ) (unpackEuler state))

def checkSharedEuler (method : Method) (count : Nat) (limits : Limits) (params : EulerParameters Float)
    (initial : Array Float) (steps : Array Step) : Except Rejection (List Summary) := do
  let exact ← eulerSetup method params initial.size
  check (sharedEulerAdapter method params exact) eulerPrecision count limits initial steps

def EulerFirstRejection (method : Method) (count : Nat) (limits : Limits)
    (params : EulerParameters Float) (initial : Array Float) (steps : Array Step)
    (r : Rejection) : Prop :=
  match eulerSetup method params initial.size with
  | .error e => r = e
  | .ok exact => TraceFirstRejection (sharedEulerAdapter method params exact)
      eulerPrecision count limits initial steps r

theorem checkSharedEuler_rejection_iff (method : Method) (count : Nat)
    (limits : Limits) (params : EulerParameters Float) (initial : Array Float)
    (steps : Array Step) (r : Rejection) :
    (checkSharedEuler method count limits params initial steps = .error r ↔
      EulerFirstRejection method count limits params initial steps r) ∧
    (EulerFirstRejection method count limits params initial steps r →
      0 < r.step → ∀ steps' : Array Step, steps'.size = count →
        steps'.toList.take r.step = steps.toList.take r.step →
        checkSharedEuler method count limits params initial steps' = .error r) := by
  unfold checkSharedEuler EulerFirstRejection
  cases hsetup : eulerSetup method params initial.size with
  | error e =>
    constructor
    · change Except.error e = Except.error r ↔ r = e
      simp [eq_comm]
    · intro hr positive
      change r = e at hr
      have hzero : e.step = 0 := by
        unfold eulerSetup at hsetup
        simp only [bind, Except.bind, throw] at hsetup
        split at hsetup
        · cases hsetup
          rfl
        split at hsetup
        · cases hsetup
          rfl
        split at hsetup
        · cases hsetup
          rfl
        cases hd : decodeEulerParameters params <;> simp [hd, Except.mapError] at hsetup
        cases hsetup
        rfl
      rw [hr, hzero] at positive
      omega
  | ok exact =>
    constructor
    · change check (sharedEulerAdapter method params exact) eulerPrecision count limits initial steps =
        .error r ↔ TraceFirstRejection (sharedEulerAdapter method params exact)
          eulerPrecision count limits initial steps r
      exact check_firstRejection_iff
    · intro h positive replacement size same
      change TraceFirstRejection (sharedEulerAdapter method params exact) eulerPrecision count
        limits initial steps r at h
      change check (sharedEulerAdapter method params exact) eulerPrecision count limits initial
        replacement = .error r
      exact check_firstRejection_iff.mpr (h.replaceSuffix positive size same)

theorem sharedEulerAdapter_eq (method : Method) (native : EulerParameters Float) (exact : EulerParameters ℚ) :
    sharedEulerAdapter method native exact = eulerAdapter method native exact := by
  have enclose : sharedIntervalEulerStep method exact.dx exact.gamma = intervalEulerStep method exact.dx exact.gamma := by
    funext dt box
    simp only [sharedIntervalEulerStep, intervalEulerStep, sharedAuditedEulerStep_eq]
  unfold sharedEulerAdapter eulerAdapter
  simp only [sharedEulerStep_eq, enclose]

theorem sharedEulerExact_eq (method : Method) (dx gamma dt : ℚ) (state : Array ℝ) :
    sharedEulerExact method dx gamma dt state = eulerExact method dx gamma dt state := by
  simp only [sharedEulerExact, sharedEulerStep_eq, eulerExact]

theorem checkSharedEuler_eq (method : Method) (count : Nat) (limits : Limits) (params : EulerParameters Float)
    (initial : Array Float) (steps : Array Step) :
    checkSharedEuler method count limits params initial steps = checkEuler method count limits params initial steps := by
  simp only [checkSharedEuler, checkEuler, sharedEulerAdapter_eq]

private theorem sharedEulerAdapter_sound (method : Method) (native : EulerParameters Float)
    (exact : EulerParameters ℚ) :
    AdapterSound (sharedEulerAdapter method native exact)
      (sharedEulerExact method exact.dx exact.gamma) := by
  intro dt box state next contained success
  exact collectEulerEnclosure_sound exact.dx exact.gamma dt (sharedAuditedEulerStep method)
    (sharedEulerStep method (exact.dx : ℝ) (exact.gamma : ℝ) Real.sqrt (dt : ℝ))
    sharedAuditedEulerStep_fits contained success

theorem checkSharedEuler_sound {method : Method} {count : Nat} {limits : Limits} {params : EulerParameters Float}
    {initial : Array Float} {steps : Array Step} {reports : List Summary}
    (h : checkSharedEuler method count limits params initial steps = .ok reports) :
    ∃ (exact : EulerParameters ℚ) (initialState : Array ℝ) (box : Array Dyadic) (rest : List Summary),
      E1.value params.dx = some exact.dx ∧ E1.value params.gamma = some exact.gamma ∧
      E1.value params.cfl = some exact.cfl ∧ E1.value params.cflMax = some exact.cflMax ∧
      eulerMargin ≤ exact.dx ∧ 1 < exact.gamma ∧ 0 < exact.cfl ∧ exact.cfl ≤ exact.cflMax ∧
      ArrayRel (fun w r => ∃ q : ℚ, E1.value w = some q ∧ (q : ℝ) = r) initial initialState ∧
      Enclosed box initialState ∧ (∀ i (hi : i < box.size), box[i].lo = box[i].hi) ∧
      reports = ⟨0, 0⟩ :: rest ∧
      TraceSound (sharedEulerAdapter method params exact) (sharedEulerExact method exact.dx exact.gamma)
        limits initial initialState box steps.toList rest := by
  exact checkWithEulerSetup_sound (sharedEulerAdapter method params)
    (fun exact => sharedEulerExact method exact.dx exact.gamma) (sharedEulerAdapter_sound method params) h

end CFDLean.Exec.E1.Interval
