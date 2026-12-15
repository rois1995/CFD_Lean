import CFDLean.Exec.FV.Contracts.HighOrderBinary64.StageBounds

namespace CFDLean.Exec.FV.Contracts.HighOrderBinary64

open E1.Interval FV1D

def decodeWord (word : Float) : Except Reason {q : ℚ // E1.value word = some q} :=
  match E1.value word with
  | some q => .ok ⟨q, rfl⟩
  | none => .error (.interval .nonfinite)

structure Parameters where
  method : Method
  widthWord : Float
  epsilonWord : Float
  width : ℚ
  epsilon : ℚ
  widthDecoded : E1.value widthWord = some width
  epsilonDecoded : E1.value epsilonWord = some epsilon
  widthPositive : 0 < width
  budgets : Budgets

def parameters (method : Method) (width epsilon : Float) (budgets : Budgets) : Except Reason Parameters := do
  let ⟨dx, hWidth⟩ ← decodeWord width
  let ⟨eps, hEpsilon⟩ ← decodeWord epsilon
  if h : 0 < dx then
    if (method == .wenoJS5 && eps ≤ 0) || budgets.width < 0 || budgets.weightedL1 < 0 then
      .error (.interval .invalidParameters)
    else
      return ⟨method, width, epsilon, dx, eps, hWidth, hEpsilon, h, budgets⟩
  else
    .error (.interval .invalidParameters)

def precision : Nat := 96

def Method.workingPrecision : Method → Nat
  | .musclVanLeer => precision
  | .wenoJS5 => 1024

abbrev Frame := _root_.Vector (Array Float) 6

def feInput (label : Fin 5) : Option (Fin 6) :=
  match (ssprk3Tableau (0 : Float)).instruction label with
  | .fe _ input => some ⟨input.val, input.isLt.trans (Nat.succ_lt_succ label.isLt)⟩
  | .blend .. => none

private def vanLeerProduct {α : Type} [Scalar α] (state : Array α) (i : Fin state.size) : α :=
  (state[i] - state[prevIdx i]) * (state[nextIdx i] - state[i])

/-- The caller has audited this interval using the shared van Leer sign predicate. -/
def checkBranch {p : Nat} (product : Eval p) (nativePositive : Bool) : Except Reason Unit := do
  let enclosure ← product.result.mapError .interval
  match positive enclosure with
  | .undecided => .error (.interval .undecidedSign)
  | .yes => if nativePositive then .ok () else .error .branchMismatch
  | .no => if nativePositive then .error .branchMismatch else .ok ()

def checkVanLeerBranches {p : Nat} (state : IntervalState p) (native : Array Float) : Except Reason Unit := do
  if h : state.size = native.size then
    for i in List.finRange state.size do
      let word := vanLeerProduct native (Fin.cast h i)
      if !word.isFinite then throw (.interval .nonfinite)
      checkBranch (vanLeerProduct state i) (ScalarSign.isPos word)
  else
    throw (.interval .shape)

def checkCfl (cfg : Parameters) (step radius : ℚ) : Except Reason Unit :=
  if radius < 0 then .error (.interval .invalidParameters)
  else if step * radius / cfg.width > 1/2 then .error .certificateCfl
  else .ok ()

theorem checkCfl_sound {cfg : Parameters} {step radius : ℚ} (h : checkCfl cfg step radius = .ok ()) :
    0 ≤ radius ∧ step * radius / cfg.width ≤ 1/2 := by
  unfold checkCfl at h
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i hRadius hCfl
  exact ⟨le_of_not_gt hRadius, le_of_not_gt hCfl⟩

def cflAudit {p : Nat} (cfg : Parameters) (step : ℚ) (native : Frame) : StageAudit p :=
  let physics := FV1DDriver.burgersPhysics (cfg.method.reconstruction cfg.epsilonWord)
    (.uniform cfg.widthWord) native[0].size
  fun label _ => do
    let some input := feInput label | throw (.interval .shape)
    let (radiusWord, _) ← (physics.radius native[input]).mapError (fun _ => .interval .nonfinite)
    let radius ← (decode radiusWord).mapError .interval
    checkCfl cfg step radius

def branchAudit {p : Nat} (native : Frame) : StageAudit p :=
  fun label state => do
    let some input := feInput label | throw (.interval .shape)
    checkVanLeerBranches state native[input]

end CFDLean.Exec.FV.Contracts.HighOrderBinary64
