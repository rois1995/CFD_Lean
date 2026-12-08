import CFDLean.Exec.E1.RestartArithmetic
import CFDLean.Exec.E1.RestartGuard
import CFDLean.Exec.FV.SSPRK3Slots
import CFDLean.Exec.RestartRadius

namespace CFDLean.Exec.E1.Restart

open CFDLean.Burgers.Rusanov CFDLean.Time
open CFDLean.Exec.E1.Interval (Method)

inductive Diagnosis where
  | radiusSensitive | failsAtCenter | endpointLimit
  deriving DecidableEq, Repr

inductive Failure where
  | shape | nonfinite | resourceLimit | invalidParameters | coefficientWords
  | wordBinding | cflCap | contractionDomain
  | contractionGuard (stage : Nat) (diagnosis : Diagnosis)
  | errorBudget
  deriving DecidableEq, Repr

structure Rejection where
  reason : Failure
  atStep : Nat
  deriving DecidableEq, Repr

structure Record where
  dt : Float
  stages : Array (Array Float)
  deriving Inhabited

def Record.output (r : Record) : Array Float := r.stages.back!

def nativeStages (method : Method) (dx dt : Float) (old : Array Float) : Array (Array Float) :=
  match method with
  | .forwardEuler => #[eulerStepArray dx dt old]
  | .ssprk3 =>
    let s := SSPRK3.observe dx dt old default
    #[s.first, s.second, s.blend, s.third, s.output]

def stageWords (a : Array (Array Float)) : Array (Array UInt64) := a.map (·.map Float.toBits)

structure Frame (n : Nat) (words : Array Float) where
  rats : Array ℚ
  sameSize : words.size = n
  decoded : words.mapM value = some rats

def Frame.vec {n : Nat} {w : Array Float} (f : Frame n w) : Fin n → ℚ := view n f.rats

def decodeFrame (n : Nat) (words : Array Float) : Except Failure (Frame n words) :=
  if h : words.size = n then
    match hd : words.mapM value with
    | none => .error .nonfinite
    | some qs => .ok ⟨qs, h, hd⟩
  else .error .shape

def shared {n : Nat} (u : Fin n → ℚ) (A : ℚ) : Prop := ∀ i, |u i| ≤ A

instance {n : Nat} (u : Fin n → ℚ) (A : ℚ) : Decidable (shared u A) :=
  inferInstanceAs (Decidable (∀ i, |u i| ≤ A))

theorem shared_real {n : Nat} {u : Fin n → ℚ} {A : ℚ} (h : shared u A) :
    real u ∈ Set.Icc (fun _ => -(A : ℝ)) (fun _ => (A : ℝ)) := by
  have hc i : |real u i| ≤ (A : ℝ) := by
    change |(u i : ℝ)| ≤ _
    exact_mod_cast h i
  exact ⟨fun i => (abs_le.mp (hc i)).1, fun i => (abs_le.mp (hc i)).2⟩

def ensureShared {n : Nat} (u : Fin n → ℚ) (A : ℚ) :
    Except Failure {_ok : Unit // shared u A} :=
  if h : shared u A then .ok ⟨(), h⟩ else .error .contractionDomain

def stageGuard {n : Nat} [NeZero n] (dx dt : ℚ) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (u : Fin n → ℚ) (radius : ℚ) (stage : Nat) :
    Except Failure {_ok : Unit //
      contractsOn (eulerStep (finGrid n) (dx : ℝ) (dt : ℝ)) (near (real u) (radius : ℝ))} :=
  let g := finGrid n
  let lo := fun i => u i - radius
  let hi := fun i => u i + radius
  if h : guard g (dt/dx) lo hi = true then
    .ok ⟨(), by
      intro a b ha hb
      exact guard_contraction g hdx hdt lo hi h
        (by simpa only [near, real, lo, hi, Rat.cast_sub, Rat.cast_add] using ha)
        (by simpa only [near, real, lo, hi, Rat.cast_sub, Rat.cast_add] using hb)⟩
  else
    .error (.contractionGuard stage
      (if guard g (dt/dx) u u then .radiusSensitive
       else if ∀ i, (cellGuard g (dt/dx) lo hi i).isSome then .failsAtCenter
       else .endpointLimit))

def StepContraction {n : Nat} [NeZero n] (method : Method) (dx dt A radius : ℚ)
    (w : Fin n → ℚ) : Prop :=
  ∀ q : Fin n → ℝ, q ∈ Set.Icc (fun _ => -(A : ℝ)) (fun _ => (A : ℝ)) →
    l1Distance q (real w) ≤ (radius : ℝ) →
    l1Distance (realStep method dx dt q) (realStep method dx dt (real w)) ≤
      l1Distance q (real w)

def feContract {n : Nat} [NeZero n] {dx dt A r : ℚ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (w y : Fin n → ℚ) :
    Except Failure {_ok : Unit // StepContraction .forwardEuler dx dt A r w} := do
  if h : 4*A*dt ≤ dx then
    let x ← ensureShared w A
    let _ ← ensureShared y A
    return ⟨(), fun _ hq _ => eulerStep_l1_contraction (finGrid n)
      (by exact_mod_cast hdx) (by exact_mod_cast hdt) (by exact_mod_cast h)
      hq (shared_real x.property)⟩
  else
    let c ← stageGuard dx dt hdx hdt w r 1
    return ⟨(), by
      intro q _ h
      have hw : l1Distance (real w) (real w) ≤ (r : ℝ) := by
        rw [distance_self]
        exact (distance_nonneg _ _).trans h
      exact c.property (near_of_distance h) (near_of_distance hw)⟩

private structure Kernels where
  stages : Method → Float → Float → Array Float → Array (Array Float)
  euler : {n : Nat} → ℚ → ℚ → (Fin n → ℚ) → Array ℚ
  step : {n : Nat} → Method → ℚ → ℚ → (Fin n → ℚ) → Array ℚ
  stages_eq : stages = nativeStages
  euler_eq : @euler = @ratEuler
  step_eq : @step = @ratStep

private def legacyKernels : Kernels := ⟨nativeStages, @ratEuler, @ratStep, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
private def sspContractWith (kernels : Kernels) {n : Nat} [NeZero n] {dx dt A r : ℚ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hA : 0 ≤ A) (w y₁ y₂ z y₃ : Fin n → ℚ) :
    Except Failure {_ok : Unit // StepContraction .ssprk3 dx dt A r w} := do
  if h : 4*A*dt ≤ dx then
    let x ← ensureShared w A
    let _ ← ensureShared y₁ A
    let _ ← ensureShared y₂ A
    let _ ← ensureShared z A
    let _ ← ensureShared y₃ A
    return ⟨(), fun _ hq _ => ssprk3Step_l1_contraction (finGrid n)
      (by exact_mod_cast hdx) (by exact_mod_cast hdt) (by exact_mod_cast hA)
      (by exact_mod_cast h) hq (shared_real x.property)⟩
  else
    let h₁ ← stageGuard dx dt hdx hdt w r 1
    let s₁ := r + ratDistance (view n (kernels.euler dx dt w)) y₁
    let h₂ ← stageGuard dx dt hdx hdt y₁ s₁ 2
    let s₂ := s₁ + ratDistance (view n (kernels.euler dx dt y₁)) y₂
    let sz := (3/4)*r + (1/4)*s₂ + ratDistance (ratMix (3/4) w (1/4) y₂) z
    let h₃ ← stageGuard dx dt hdx hdt z sz 3
    return ⟨(), by
      intro q _ h
      have second := h₂.property
      simp only [s₁, kernels.euler_eq, Rat.cast_add, cast_distance, cast_euler] at second
      have third := h₃.property
      simp only [sz, s₂, s₁, kernels.euler_eq, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat,
        cast_distance, cast_euler, cast_mix] at third
      exact local_ssprk3_contraction (eulerStep (finGrid n) (dx : ℝ) (dt : ℝ))
        q (real w) (real y₁) (real y₂) (real z) (r : ℝ) h h₁.property second third⟩

def sspContract {n : Nat} [NeZero n] {dx dt A r : ℚ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hA : 0 ≤ A) (w y₁ y₂ z y₃ : Fin n → ℚ) :
    Except Failure {_ok : Unit // StepContraction .ssprk3 dx dt A r w} :=
  sspContractWith legacyKernels hdx hdt hA w y₁ y₂ z y₃

private def methodContractWith (kernels : Kernels) {n : Nat} [NeZero n] {dx dt A radius : ℚ} (method : Method)
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hA : 0 ≤ A) (old after : Fin n → ℚ)
    (words : Array (Array Float)) :
    Except Failure {_ok : Unit // StepContraction method dx dt A radius old} :=
  match method with
  | .forwardEuler => feContract hdx hdt old after
  | .ssprk3 => do
    let y₁ ← decodeFrame n words[0]!
    let y₂ ← decodeFrame n words[1]!
    let z ← decodeFrame n words[2]!
    let y₃ ← decodeFrame n words[3]!
    sspContractWith kernels hdx hdt hA old y₁.vec y₂.vec z.vec y₃.vec

def methodContract {n : Nat} [NeZero n] {dx dt A radius : ℚ} (method : Method)
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hA : 0 ≤ A) (old after : Fin n → ℚ)
    (words : Array (Array Float)) :
    Except Failure {_ok : Unit // StepContraction method dx dt A radius old} :=
  methodContractWith legacyKernels method hdx hdt hA old after words

structure ValidStep {n : Nat} [NeZero n] (method : Method) (dxWord : Float)
    (dx A radius : ℚ) (before : Array Float) (old : Frame n before) (s : Record) where
  dt : ℚ
  timeDecoded : value s.dt = some dt
  timeNonneg : 0 ≤ dt
  cap : 2*A*dt ≤ dx
  after : Frame n s.output
  words : stageWords s.stages = stageWords (nativeStages method dxWord s.dt before)
  contract : StepContraction method dx dt A radius old.vec

private def certifyStepWith (kernels : Kernels) {n : Nat} [NeZero n] (method : Method) (dxWord : Float)
    {dx A radius : ℚ} (hdx : 0 < dx) (hA : 0 ≤ A)
    {before : Array Float} (old : Frame n before) (s : Record) :
    Except Failure (ValidStep method dxWord dx A radius before old s) := do
  match ht : value s.dt with
  | none => throw .nonfinite
  | some dt =>
    if hdt : 0 ≤ dt then
      if cap : 2*A*dt ≤ dx then
        if s.stages.size ≠ (if method = .ssprk3 then 5 else 1) ∨
            s.stages.any (fun stage => stage.size ≠ n) then throw .shape
        if s.stages.any (fun stage => stage.any (!·.isFinite)) then throw .nonfinite
        let after ← decodeFrame n s.output
        if words : stageWords s.stages = stageWords (kernels.stages method dxWord s.dt before) then
          let contract ← methodContractWith kernels (radius := radius) method hdx hdt hA old.vec after.vec s.stages
          return ⟨dt, ht, hdt, cap, after, by simpa only [kernels.stages_eq] using words, contract.property⟩
        else throw .wordBinding
      else throw .cflCap
    else throw .invalidParameters

def certifyStep {n : Nat} [NeZero n] (method : Method) (dxWord : Float)
    {dx A radius : ℚ} (hdx : 0 < dx) (hA : 0 ≤ A)
    {before : Array Float} (old : Frame n before) (s : Record) :
    Except Failure (ValidStep method dxWord dx A radius before old s) :=
  certifyStepWith legacyKernels method dxWord hdx hA old s

structure Prefix where
  weighted : ℚ
  perCell : ℚ
  defect : ℚ
  deriving DecidableEq, Repr, Inhabited

def defect {n : Nat} (method : Method) (dx dt : ℚ) (u v : Fin n → ℚ) : ℚ :=
  ratDistance (view n (ratStep method dx dt u)) v

def summarize (dx radius localDefect : ℚ) : Prefix :=
  ⟨dx * (radius + localDefect), radius + localDefect, dx * localDefect⟩

/-- Each constructor links the exact timestep, the ordered native words, and the next radius. -/
inductive CheckedTrace {n : Nat} [NeZero n] (method : Method) (dxWord : Float)
    (dx A budget : ℚ) : {before : Array Float} → Frame n before → ℚ →
      List Record → List Prefix → Prop
  | nil {before : Array Float} (old : Frame n before) (r : ℚ) : CheckedTrace method dxWord dx A budget old r [] []
  | cons {before : Array Float} {old : Frame n before} {r : ℚ} {s : Record}
      (checked : ValidStep method dxWord dx A r before old s) {tail : List Record}
      {reports : List Prefix}
      (within : (summarize dx r (defect method dx checked.dt old.vec checked.after.vec)).weighted ≤ budget)
      (rest : CheckedTrace method dxWord dx A budget checked.after
        (r + defect method dx checked.dt old.vec checked.after.vec) tail reports) :
      CheckedTrace method dxWord dx A budget old r (s :: tail)
        (summarize dx r (defect method dx checked.dt old.vec checked.after.vec) :: reports)

private def scanWith (kernels : Kernels) {n : Nat} [NeZero n] (method : Method) (dxWord : Float) {dx A : ℚ}
    (hdx : 0 < dx) (hA : 0 ≤ A) (budget : ℚ) (k : Nat)
    {before : Array Float} (old : Frame n before) (r : ℚ) (steps : List Record) :
    Except Rejection {reports : List Prefix // CheckedTrace method dxWord dx A budget old r steps reports} :=
  match steps with
  | [] => .ok ⟨[], .nil old r⟩
  | s :: tail => do
    let checked ← (certifyStepWith kernels method dxWord hdx hA (radius := r) old s).mapError (⟨·, k⟩)
    let d := ratDistance (view n (kernels.step method dx checked.dt old.vec)) checked.after.vec
    have sameDefect : d = defect method dx checked.dt old.vec checked.after.vec := by
      simp only [d, defect, kernels.step_eq]
    let p := summarize dx r d
    if within : p.weighted ≤ budget then
      let rest ← scanWith kernels method dxWord hdx hA budget (k+1) checked.after (RestartRadius.advance r d) tail
      have within' : (summarize dx r (defect method dx checked.dt old.vec checked.after.vec)).weighted ≤ budget := by
        simpa only [← sameDefect] using within
      have tailProof : CheckedTrace method dxWord dx A budget checked.after
          (r + defect method dx checked.dt old.vec checked.after.vec) tail rest.val := by
        simpa only [RestartRadius.advance, ← sameDefect] using rest.property
      return ⟨p :: rest.val, by
        simpa only [← sameDefect] using CheckedTrace.cons checked within' tailProof⟩
    else throw ⟨.errorBudget, k⟩

def scan {n : Nat} [NeZero n] (method : Method) (dxWord : Float) {dx A : ℚ}
    (hdx : 0 < dx) (hA : 0 ≤ A) (budget : ℚ) (k : Nat)
    {before : Array Float} (old : Frame n before) (r : ℚ) (steps : List Record) :
    Except Rejection {reports : List Prefix // CheckedTrace method dxWord dx A budget old r steps reports} :=
  scanWith legacyKernels method dxWord hdx hA budget k old r steps

def maxAbs {n : Nat} (u : Fin n → ℚ) : ℚ :=
  (List.ofFn fun i => |u i|).foldr max 0

private theorem le_foldMax (l : List ℚ) (v : ℚ) (hv : v ∈ l) : v ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hv
  | cons a rest ih =>
    simp only [List.mem_cons, List.foldr_cons] at hv ⊢
    rcases hv with rfl | hv
    · exact le_max_left _ _
    · exact (ih hv).trans (le_max_right _ _)

theorem maxAbs_nonneg {n : Nat} (u : Fin n → ℚ) : 0 ≤ maxAbs u := by
  unfold maxAbs
  induction (List.ofFn fun i => |u i|) with
  | nil => exact le_rfl
  | cons a tail ih => exact ih.trans (le_max_right _ _)

theorem maxAbs_shared {n : Nat} (u : Fin n → ℚ) : shared u (maxAbs u) :=
  fun i => le_foldMax _ _ (by simp)

def CoefficientsOK (method : Method) (coeffs : Array UInt64) : Prop :=
  method = .ssprk3 → coeffs = SSPRK3.coefficientWords ∧
    SSPRK3.kernelCoefficientWords = SSPRK3.coefficientWords

instance (method : Method) (coeffs : Array UInt64) : Decidable (CoefficientsOK method coeffs) :=
  inferInstanceAs (Decidable (method = .ssprk3 → coeffs = SSPRK3.coefficientWords ∧
    SSPRK3.kernelCoefficientWords = SSPRK3.coefficientWords))

structure CheckedRun (method : Method) (dxWord : Float) (budget : ℚ) (coeffs : Array UInt64)
    (initial : Array Float) (steps : List Record) where
  dx : ℚ
  widthDecoded : value dxWord = some dx
  widthPos : 0 < dx
  coefficientBinding : CoefficientsOK method coeffs
  n : Nat
  nonzero : NeZero n
  first : Frame n initial
  reports : List Prefix
  trace : @CheckedTrace n nonzero method dxWord dx (maxAbs first.vec) budget initial first 0 steps reports

private def checkWith (kernels : Kernels) (method : Method) (dxWord : Float) (budget : ℚ) (count : Nat)
    (coeffs : Array UInt64) (initial : Array Float) (steps : Array Record) :
    Except Rejection (CheckedRun method dxWord budget coeffs initial steps.toList) := do
  let n := initial.size
  if n > 4096 ∨ count = 0 ∨ count > 4096 ∨ n*count > 262144 then throw ⟨.resourceLimit, 0⟩
  if steps.size ≠ count then throw ⟨.shape, 0⟩
  if hn : n ≠ 0 then
    let _ : NeZero n := ⟨hn⟩
    match hx : value dxWord with
    | none => throw ⟨.nonfinite, 0⟩
    | some dx =>
      if hdx : 0 < dx then
        if budget < 0 ∨ budget.num.natAbs ≥ 2^2048 ∨ budget.den ≥ 2^2048 then
          throw ⟨.invalidParameters, 0⟩
        if hcoeff : CoefficientsOK method coeffs then
          let first ← (decodeFrame n initial).mapError (⟨·, 0⟩)
          let res ← scanWith kernels method dxWord hdx (maxAbs_nonneg first.vec) budget 1 first 0 steps.toList
          return ⟨dx, hx, hdx, hcoeff, n, inferInstance, first, res.val, res.property⟩
        else throw ⟨.coefficientWords, 0⟩
      else throw ⟨.invalidParameters, 0⟩
  else throw ⟨.resourceLimit, 0⟩

def check (method : Method) (dxWord : Float) (budget : ℚ) (count : Nat)
    (coeffs : Array UInt64) (initial : Array Float) (steps : Array Record) :
    Except Rejection (CheckedRun method dxWord budget coeffs initial steps.toList) :=
  checkWith legacyKernels method dxWord budget count coeffs initial steps

def sharedNativeStages (method : Method) (dx dt : Float) (old : Array Float) : Array (Array Float) :=
  let step := Method.sharedStep .forwardEuler dx dt
  match method with
  | .forwardEuler => #[step old]
  | .ssprk3 =>
    (FV.ssprk3Slots (0 : Float) step axpby old).toArray

theorem sharedNativeStages_eq (method : Method) (dx dt : Float) (old : Array Float) :
    sharedNativeStages method dx dt old = nativeStages method dx dt old := by
  have fe : Method.sharedStep .forwardEuler dx dt = eulerStepArray dx dt := by
    funext a
    exact Method.sharedStep_eq .forwardEuler dx dt a
  unfold sharedNativeStages
  rw [fe]
  cases method <;> rfl


private def sharedKernels : Kernels :=
  ⟨sharedNativeStages, @sharedRatEuler, @sharedRatStep, funext fun method => funext fun dx =>
    funext fun dt => funext (sharedNativeStages_eq method dx dt),
    funext fun _ => funext fun dx => funext fun dt => funext (sharedRatEuler_eq dx dt),
    funext fun _ => funext fun method => funext fun dx => funext fun dt =>
      funext (sharedRatStep_eq method dx dt)⟩

private theorem sharedKernels_eq : sharedKernels = legacyKernels := by
  unfold sharedKernels legacyKernels
  congr 1
  · exact sharedKernels.stages_eq
  · exact sharedKernels.euler_eq
  · exact sharedKernels.step_eq

def checkRestart (method : Method) (dxWord : Float) (budget : ℚ) (count : Nat)
    (coeffs : Array UInt64) (initial : Array Float) (steps : Array Record) :
    Except Rejection (CheckedRun method dxWord budget coeffs initial steps.toList) :=
  checkWith sharedKernels method dxWord budget count coeffs initial steps

theorem checkRestart_eq (method : Method) (dxWord : Float) (budget : ℚ) (count : Nat)
    (coeffs : Array UInt64) (initial : Array Float) (steps : Array Record) :
    checkRestart method dxWord budget count coeffs initial steps =
      check method dxWord budget count coeffs initial steps := by
  simp only [checkRestart, check, sharedKernels_eq]

def checkShared (method : Method) (dxWord : Float) (budget : ℚ) (count : Nat)
    (coeffs : Array UInt64) (initial : Array Float) (steps : Array Record) :
    Except Rejection (CheckedRun method dxWord budget coeffs initial steps.toList) :=
  checkRestart method dxWord budget count coeffs initial steps

theorem checkShared_eq (method : Method) (dxWord : Float) (budget : ℚ) (count : Nat)
    (coeffs : Array UInt64) (initial : Array Float) (steps : Array Record) :
    checkShared method dxWord budget count coeffs initial steps =
      check method dxWord budget count coeffs initial steps :=
  checkRestart_eq method dxWord budget count coeffs initial steps

end CFDLean.Exec.E1.Restart
