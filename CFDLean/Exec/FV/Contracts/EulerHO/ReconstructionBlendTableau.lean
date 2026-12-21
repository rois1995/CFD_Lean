import CFDLean.Exec.FV.Contracts.EulerHO.ReconstructionBlendExecution

/-! Transport and arithmetic defects follow the actual FE and convex-combination visits. -/

namespace CFDLean.Exec.FV.Contracts.EulerHO

open Lean EulerBoundary E1.Interval
open scoped E1

private def interval (p : Nat) (q : ℚ) : Eval p := ⟨round p q q⟩

private def digest (row : Json) : String := CaseFile.Sha256.hash row.compress.toUTF8

private def emit {p : Nat} (value : Eval p) (identity : Option String := none) : Except String Json :=
  match value.result with
  | .error _ => .error "interval-inconclusive-reconstruction-tableau"
  | .ok bound => .ok (blendIntervalJson (some p) (some bound) identity)

private def rational (value : Json) : Except String ℚ := do
  let [n, d] := (← value.getStr?).splitOn "/" | throw "bad-reconstruction-rational"
  let some numerator := n.toInt? | throw "bad-reconstruction-numerator"
  let some denominator := d.toNat? | throw "bad-reconstruction-denominator"
  unless denominator > 0 do throw "bad-reconstruction-denominator"
  return (numerator : ℚ) / denominator

private def enclosure (p : Nat) (value : Json) : Except String (Eval p) := do
  let lo ← rational (← value.getObjVal? "lower")
  let hi ← rational (← value.getObjVal? "upper")
  return ⟨round p lo hi⟩

structure CombinationEntropyEvaluation (p : Nat) where
  weighted : Eval p
  output : Eval p
  difference : Eval p
  identical : Bool

def evaluateCombinationEntropy (p : Nat) (gamma a b : ℚ)
    (left right output : CartesianEuler.State ℚ) : CombinationEntropyEvaluation p :=
  let entropy := stateEntropy p (epoLogTerms p) gamma
  let same := left == right && right == output
  let observed := entropy output
  let weighted := if same then observed
    else interval p a * entropy left + interval p b * entropy right
  ⟨weighted, observed, if same then 0 else observed - weighted, same⟩

/-- The arithmetic ledger encloses the signed difference on the recorded
decoded combination output and its weighted input entropies. -/
theorem evaluateCombinationEntropy_sound (p : Nat) (gamma a b : ℚ)
    (left right output : CartesianEuler.State ℚ) (weights : a + b = 1) :
    let realEntropy := fun u : CartesianEuler.State ℚ =>
      Multidimensional.physicalEulerEntropy gamma (EulerFace.castState u.get)
    let weighted := (a : ℝ) * realEntropy left + (b : ℝ) * realEntropy right
    let report := evaluateCombinationEntropy p gamma a b left right output
    report.weighted.Fits weighted ∧ report.output.Fits (realEntropy output) ∧
      report.difference.Fits (realEntropy output - weighted) := by
  dsimp only
  unfold evaluateCombinationEntropy
  dsimp only
  have observed := stateEntropy_sound p (epoLogTerms p) gamma output
  by_cases same : left == right && right == output
  · have eq := same
    simp only [Bool.and_eq_true, beq_iff_eq] at eq
    obtain ⟨lr, ro⟩ := eq
    simp only [same, ite_true]
    subst left
    subst right
    have realWeights : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast weights
    rw [← add_mul, realWeights, one_mul, sub_self]
    exact ⟨observed, observed, budgetZeroFits p⟩
  · simp only [same]
    have leftFits := stateEntropy_sound p (epoLogTerms p) gamma left
    have rightFits := stateEntropy_sound p (epoLogTerms p) gamma right
    have weighted := Eval.fitsAdd (Eval.fitsMul (Eval.fitsConstant p a) leftFits)
      (Eval.fitsMul (Eval.fitsConstant p b) rightFits)
    exact ⟨weighted, observed, Eval.fitsSub observed weighted⟩

def reconstructionCombination (c : PhysicalConfig) (method : FV1D.TimeIntegrator)
    (label : Nat) (left right output : Cells Float c.mesh.cells) : Except StageFailure Json := do
  let fail (reason : String) : StageFailure := ⟨{ reason }, label, none, false⟩
  let tab := stageTableau (α := ℚ) method
  let id ← if h : label < tab.count then pure (⟨label,h⟩ : Fin tab.count)
    else throw (fail "blend-reconstruction-label")
  let .blend a _ b _ := tab.instruction id | throw (fail "blend-reconstruction-label")
  unless a+b == 1 && 0 ≤ a && 0 ≤ b do throw (fail "blend-reconstruction-weights")
  let l ← (decodedCells left).mapError fun p => fail p.reason
  let r ← (decodedCells right).mapError fun p => fail p.reason
  let out ← (decodedCells output).mapError fun p => fail p.reason
  let cells ← (List.finRange c.mesh.cells).toArray.mapM fun i => do
    let p := 160
    let entropy := evaluateCombinationEntropy p c.gammaExact a b l[i] r[i] out[i]
    let exact := Vector.ofFn fun k : Fin 4 => out[i][k] - (a * l[i][k] + b * r[i][k])
    return Json.mkObj [("cell", toJson i.val), ("weighted_input_entropy", ← (emit entropy.weighted).mapError fail),
      ("output_entropy", ← (emit entropy.output).mapError fail),
      ("entropy_defect", ← (emit entropy.difference (if entropy.identical then some "identical-combination" else none)).mapError fail),
      ("component_residual", toJson (exact.toArray.map rationalString))]
  return Json.mkObj [("label", toJson label), ("coefficients", toJson [rationalString a, rationalString b]),
    ("input_word_digests", toJson [digest (statesJson left), digest (statesJson right)]),
    ("output_words", statesJson output), ("cells", .arr cells)]

private def combinationWeights (tab : ShuOsherTableau ℚ) : Array ℚ :=
  (runTableau (M := Id) tab (T := Unit) (fun _ _ _ => ())
    (fun _ _ _ values => values)
    (fun id a l b r => (l.zipWith (fun x y => a*x + b*y) r).modify id.val (· + 1))
    () () (Array.replicate tab.count 0) : Array ℚ)

def reconstructionStepTotal (c : PhysicalConfig) (method : FV1D.TimeIntegrator)
    (step : ℚ) (rows : Array Json) (components : Json) : Except String Json := do
  let p := 160
  let table := stageTableau (α := ℚ) method
  let fe := tableauTransferWeights table
  let mixes := combinationWeights table
  let mut allowance : Eval p := 0
  let mut defect : Eval p := 0
  let mut paired := c.patches.map (fun _ => (0 : Eval p))
  let mut direct := c.patches.map (fun _ => (0 : Eval p))
  for row in rows do
    let label ← (← row.getObjVal? "label").getNat?
    let kind ← (← row.getObjVal? "kind").getStr?
    if kind == "forward" then
      let some weight := fe[label]? | throw "blend-reconstruction-fe-weight"
      let receipt ← row.getObjVal? "reconstruction_blend"
      let cells ← (← receipt.getObjVal? "cells").getArr?
      unless cells.size == c.mesh.cells do throw "blend-reconstruction-cell-count"
      for i in List.finRange c.mesh.cells do
        let child ← enclosure p (← cells[i.val]!.getObjVal? "allowance")
        allowance := allowance + interval p (weight * c.mesh.exact.volume[i]) * child
      let patches ← (← receipt.getObjVal? "patches").getArr?
      unless patches.size == c.patches.size do throw "blend-reconstruction-patch-count"
      for j in List.finRange c.patches.size do
        let wet ← enclosure p (← patches[j.val]!.getObjVal? "paired_entropy")
        let charge ← enclosure p (← patches[j.val]!.getObjVal? "direct_charge")
        let coefficient := interval p (weight * step)
        paired := paired.modify j.val (fun prior => prior + coefficient * wet)
        direct := direct.modify j.val (fun prior => prior + coefficient * charge)
    else if kind == "blend" then
      let some weight := mixes[label]? | throw "blend-reconstruction-combination-weight"
      let receipt ← row.getObjVal? "combination_entropy_check"
      let cells ← (← receipt.getObjVal? "cells").getArr?
      unless cells.size == c.mesh.cells do throw "blend-reconstruction-cell-count"
      for i in List.finRange c.mesh.cells do
        let child ← enclosure p (← cells[i.val]!.getObjVal? "entropy_defect")
        defect := defect + interval p (weight * c.mesh.exact.volume[i]) * child
    else throw "blend-reconstruction-visit-kind"
  let byPatch (values : Array (Eval p)) := (List.finRange c.patches.size).toArray.mapM fun i => do
    let some value := values[i.val]? | throw "blend-reconstruction-patch-count"
    return Json.mkObj [("patch", toJson c.patches[i].name), ("interval", ← emit value)]
  return Json.mkObj [("weights", toJson (fe.filter (0 < ·) |>.map rationalString)),
    ("allowance", ← emit allowance), ("paired_patch_entropy", .arr (← byPatch paired)),
    ("direct_numerical_charge", .arr (← byPatch direct)),
    ("component_residual", ← components.getObjVal? "signed_component_defect"),
    ("combination_entropy_defect", ← emit defect), ("entropy_upper_bound", ← emit (allowance + defect))]

end CFDLean.Exec.FV.Contracts.EulerHO
