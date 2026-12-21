import Integrity
import CFDLean.Verification.BlocksBLKVerify
import CFDLean.Verification.BlocksHLLXVerify
import CFDLean.Verification.BlocksHOVerify
import CFDLean.Verification.BurgersB0Verify
import CFDLean.Verification.BurgersB1Verify
import CFDLean.Verification.BurgersB2Verify
import CFDLean.Verification.BurgersB3Verify
import CFDLean.Verification.BurgersB3bVerify
import CFDLean.Verification.BurgersB4Verify
import CFDLean.Verification.C5Verify
import CFDLean.Verification.FVMultidimensionalBurgers
import CFDLean.Verification.FVMultidimensionalEulerLine
import CFDLean.Verification.FVMultidimensionalEulerCartesian
import CFDLean.Verification.MD64Verify
import CFDLean.Verification.F6Verify
import CFDLean.Verification.F7Verify
import CFDLean.Verification.F8Verify
import CFDLean.Exec.FV.Contracts.EulerHO.PhysicalStage
import CFDLean.Exec.FV.Contracts.EulerHO.PeriodicLift
import CFDLean.Exec.FV.Contracts.EulerHO.PeriodicRun
import CFDLean.Exec.FV.Contracts.EulerHO.Driver
import CFDLean.Exec.FV.Contracts.EulerHO.SampleEntropy
import CFDLean.Exec.FV.Contracts.EulerHO.BoundedMeans
import CFDLean.Exec.FV.Contracts.EulerHO.CorrectionSearch
import CFDLean.Exec.FV.Contracts.EulerHO.CorrectedSamples
import CFDLean.Exec.FV.Contracts.EulerHO.CoordinateStencils
import CFDLean.Exec.FV.Contracts.EulerHO.EpoStage
import CFDLean.Exec.FV.Contracts.EulerHO.NativeRadial
import CFDLean.Exec.FV.Contracts.EulerHO.NativeSubcellRate
import CFDLean.Exec.FV.Contracts.EulerHO.NativeWeakBudget
import CFDLean.Exec.FV.Contracts.EulerHO.RadialCorrection
import CFDLean.Exec.FV.Contracts.EulerHO.WeakSubcellEntropy
import CFDLean.Exec.FV.Contracts.EulerHO.BudgetEnclosure
import CFDLean.Exec.FV.Contracts.EulerHO.BlendBalance
import CFDLean.Exec.FV.Contracts.EulerHO.ReconstructionBlendBalance
import CFDLean.Exec.FV.Contracts.EulerHO.NativeReconstructionAllowance
import CFDLean.Exec.FV.Contracts.EulerHO.ReconstructionBlendFlux
import CFDLean.Exec.FV.Contracts.EulerHO.ReconstructionBlendCheck
import CFDLean.Exec.FV.Contracts.EulerHO.ReconstructionBlendTrial
import CFDLean.Exec.FV.Contracts.EulerHO.ReconstructionBlendExecution
import CFDLean.Exec.FV.Contracts.EulerHO.ReconstructionBlendTableau
import CFDLean.Exec.FV.Contracts.EulerBoundary.AffineFrame
import CFDLean.Exec.FV.Contracts.EulerHO.FaceFactorPass
import CFDLean.Exec.FV.Contracts.EulerHO.NativeBlendTrial
import CFDLean.Exec.FV.Contracts.EulerHO.NativeFaceBlend
import CFDLean.Exec.FV.Contracts.EulerHO.BlendCellCheck
import CFDLean.Exec.FV.Contracts.EulerHO.BlendExecution
import CFDLean.Exec.FV.Contracts.EulerHO.SignedTableau
import CFDLean.Exec.FV.Contracts.EulerHO.Options
import CFDLean.Exec.FV.Contracts.Blocks.HO.SamplePolynomial
import CFDLean.Exec.FV.Contracts.EulerFace.Driver
import CFDLean.Verification.FVLongHorizon
import CFDLean.Exec.FV.Contracts.LongHorizon.NativeRun
import CFDLean.Exec.FV.Contracts.LongHorizon.Basis
import CFDLean.Exec.FV.Contracts.LongHorizon.Precision
import CFDLean.Exec.FV.Contracts.LongHorizon.ShadowStages
import CFDLean.Exec.FV.Contracts.LongHorizon.ShadowReplay
import CFDLean.Exec.FV.Contracts.Multidimensional.NativeCapture
import CFDLean.Verification.BurgersE0SharedVerify
import CFDLean.Verification.BurgersE0bVerify
import CFDLean.Verification.BurgersE0cVerify
import CFDLean.Verification.FV1DNonuniformVerify
import CFDLean.Verification.FV1DNonuniformArrayVerify
import CFDLean.Verification.FV1DUnifiedVerify
import CFDLean.Verification.ContractsC1
import CFDLean.Verification.ContractsC1Burgers
import CFDLean.Verification.ContractsBurgersUniform
import CFDLean.Verification.ContractsC1Euler
import CFDLean.Verification.ContractsC1SSP
import CFDLean.Verification.ContractsC1bTraces
import CFDLean.Verification.ContractsC1bUpdate
import CFDLean.Verification.ContractsC1bTVD
import CFDLean.Verification.ContractsGeometry
import CFDLean.Verification.ContractsGeometryPeriodic
import CFDLean.Verification.ContractsCertificateSelection
import CFDLean.Verification.ContractsDyadic
import CFDLean.Verification.ContractsShadow
import CFDLean.Verification.ContractsRun
import CFDLean.Verification.ContractsAPriori
import CFDLean.Verification.ContractsAPrioriRun
import CFDLean.Verification.ContractsAPrioriCapture
import CFDLean.Verification.ContractsAPrioriSSPRK3Capture
import CFDLean.Verification.ContractsC4
import CFDLean.Verification.ContractsFluxControl
import CFDLean.Verification.ContractsMultiBlock
import CFDLean.Verification.JST1Verify
import CFDLean.Verification.HighOrderBinary64
import CFDLean.Exec.FV.Contracts.HighOrderBinary64.Native
import Lean

open Lean

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

run_cmd do
  let env ← getEnv
  let kernel := env.checked.get
  let owns := fun n : Name => n == `CFDLean || (`CFDLean).isPrefixOf n || n == `Integrity ||
    n == `CaseFile.IndexedTopology
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array Name := #[]
  let mut modules : Array String := #[]
  for modName in env.header.moduleNames do
    if owns modName then modules := modules.push modName.toString
  logInfo ("CFDLEAN_MODULES " ++ (toJson modules).compress)
  for (n, idx) in env.const2ModIdx.toList do
    let modName := env.header.moduleNames[idx.toNat]!
    if !owns modName then continue
    let some ci := kernel.find? n | do
      logInfo ("CFDLEAN_DECL " ++ (Json.mkObj [
        ("name", toJson n.toString), ("module", toJson modName.toString),
        ("kind", toJson "compiler_metadata_only"), ("unsafe", Json.null),
        ("root", toJson false), ("axioms", toJson ([] : List String)),
        ("direct", toJson ([] : List String)), ("type", Json.null), ("raw_type", Json.null)]).compress)
      continue
    if (ci matches .axiomInfo _) && !ci.isUnsafe then
      throwError "explicit project axiom {n}"
    let isRoot := !ci.isUnsafe
    let ax ← if isRoot then do
      let found ← collectAxioms n
      pure (found.toList.mergeSort Name.lt)
    else pure []
    if ax.any (fun a => !allowed.contains a) then
      throwError "unapproved axiom in {n}: {ax}"
    let direct := ci.getUsedConstantsAsSet.toList.filter fun k =>
      match env.getModuleIdxFor? k with
      | some j => owns env.header.moduleNames[j.toNat]!
      | none => false
    let typeText ← Lean.Elab.Command.liftTermElabM do
      return toString (← Lean.PrettyPrinter.ppExpr ci.type)
    -- MR-3: theorem types also without notation and coercions (`raw_type`), compared by `scripts/verify.py`.
    let rawText ← if ci matches .thmInfo _ then
        Lean.Elab.Command.liftTermElabM do
          withOptions (fun o => (o.setBool `pp.notation false).setBool `pp.coercions false) do
            return Json.str (toString (← Lean.PrettyPrinter.ppExpr ci.type))
      else pure Json.null
    let record := Json.mkObj [
      ("name", toJson n.toString), ("module", toJson modName.toString),
      ("kind", toJson (kind ci)), ("unsafe", toJson ci.isUnsafe),
      ("root", toJson isRoot), ("axioms", toJson (ax.map Name.toString)),
      ("direct", toJson (direct.map Name.toString)),
      ("type", toJson typeText), ("raw_type", rawText)]
    logInfo ("CFDLEAN_DECL " ++ record.compress)
    if isRoot then roots := roots.push n
  let mut todo := roots.toList
  let mut seen : Std.HashSet Name := {}
  let mut leaves : List Name := []
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := kernel.find? n | throwError "missing dependency {n}"
    if ci.isUnsafe then throwError "unsafe dependency reached from a mathematical root: {n}"
    if ci matches .axiomInfo _ then leaves := n :: leaves
    todo := ci.getUsedConstantsAsSet.toList ++ todo
  if roots.isEmpty || leaves.any (fun a => !allowed.contains a) then
    throwError "kernel inventory failed the foundation policy"
  logInfo ("CFDLEAN_CLOSURE " ++ (Json.mkObj [
    ("roots", toJson roots.size), ("visited", toJson seen.size),
    ("axioms", toJson ((leaves.mergeSort Name.lt).map Name.toString)),
    ("unsafe_reached", toJson ([] : List String))]).compress)

/-! JST1 (MR-2): each of the 119 frozen paper-1 statements is bound to its proof. The axioms of every proof are in
the `CFDLEAN_DECL` records above (`scripts/verify.py` checks them against `specifications/JST1/P*-results.json`). -/

example : CFDLean.JST1.Spec.P1_1_0 := CFDLean.JST1.Proofs.p1_1_0
example : CFDLean.JST1.Spec.P1_1_1 := CFDLean.JST1.Proofs.p1_1_1
example : CFDLean.JST1.Spec.P1_1_2 := CFDLean.JST1.Proofs.p1_1_2
example : CFDLean.JST1.Spec.P1_1_3 := CFDLean.JST1.Proofs.p1_1_3
example : CFDLean.JST1.Spec.P1_1_4 := CFDLean.JST1.Proofs.p1_1_4
example : CFDLean.JST1.Spec.P1_1_5 := CFDLean.JST1.Proofs.p1_1_5
example : CFDLean.JST1.Spec.P1_1_6 := CFDLean.JST1.Proofs.p1_1_6
example : CFDLean.JST1.Spec.P1_2_0 := CFDLean.JST1.Proofs.p1_2_0
example : CFDLean.JST1.Spec.P1_2_1 := CFDLean.JST1.Proofs.p1_2_1
example : CFDLean.JST1.Spec.P1_2_2 := CFDLean.JST1.Proofs.p1_2_2
example : CFDLean.JST1.Spec.P1_2_3 := CFDLean.JST1.Proofs.p1_2_3
example : CFDLean.JST1.Spec.P1_2_4 := CFDLean.JST1.Proofs.p1_2_4
example : CFDLean.JST1.Spec.P1_2_5 := CFDLean.JST1.Proofs.p1_2_5
example : CFDLean.JST1.Spec.P1_2_6 := CFDLean.JST1.Proofs.p1_2_6
example : CFDLean.JST1.Spec.P1_2_7 := CFDLean.JST1.Proofs.p1_2_7
example : CFDLean.JST1.Spec.P1_3_1 := CFDLean.JST1.Proofs.p1_3_1
example : CFDLean.JST1.Spec.P1_3_2 := CFDLean.JST1.Proofs.p1_3_2
example : CFDLean.JST1.Spec.P1_3_3 := CFDLean.JST1.Proofs.p1_3_3
example : CFDLean.JST1.Spec.P1_3_4 := CFDLean.JST1.Proofs.p1_3_4
example : CFDLean.JST1.Spec.P1_4_0 := CFDLean.JST1.Proofs.p1_4_0
example : CFDLean.JST1.Spec.P1_4_1 := CFDLean.JST1.Proofs.p1_4_1
example : CFDLean.JST1.Spec.P1_4_2 := CFDLean.JST1.Proofs.p1_4_2
example : CFDLean.JST1.Spec.P1_4_3 := CFDLean.JST1.Proofs.p1_4_3
example : CFDLean.JST1.Spec.P1_4_3b := CFDLean.JST1.Proofs.p1_4_3b
example : CFDLean.JST1.Spec.P1_4_4 := CFDLean.JST1.Proofs.p1_4_4
example : CFDLean.JST1.Spec.P1_5_0a := CFDLean.JST1.Proofs.p1_5_0a
example : CFDLean.JST1.Spec.P1_5_0b := CFDLean.JST1.Proofs.p1_5_0b
example : CFDLean.JST1.Spec.P1_5_1 := CFDLean.JST1.Proofs.p1_5_1
example : CFDLean.JST1.Spec.P1_5_2 := CFDLean.JST1.Proofs.p1_5_2
example : CFDLean.JST1.Spec.P1_5_3 := CFDLean.JST1.Proofs.p1_5_3
example : CFDLean.JST1.Spec.P1_5_4 := CFDLean.JST1.Proofs.p1_5_4
example : CFDLean.JST1.Spec.P1_5_4b := CFDLean.JST1.Proofs.p1_5_4b
example : CFDLean.JST1.Spec.P1_5_5 := CFDLean.JST1.Proofs.p1_5_5
example : CFDLean.JST1.Spec.P1_5_6 := CFDLean.JST1.Proofs.p1_5_6
example : CFDLean.JST1.Spec.P1_5_7 := CFDLean.JST1.Proofs.p1_5_7
example : CFDLean.JST1.Spec.P1_5_8 := CFDLean.JST1.Proofs.p1_5_8
example : CFDLean.JST1.Spec.P2_6_1 := CFDLean.JST1.Proofs.p2_6_1
example : CFDLean.JST1.Spec.P2_6_2 := CFDLean.JST1.Proofs.p2_6_2
example : CFDLean.JST1.Spec.P2_6_3 := CFDLean.JST1.Proofs.p2_6_3
example : CFDLean.JST1.Spec.P2_6_4 := CFDLean.JST1.Proofs.p2_6_4
example : CFDLean.JST1.Spec.P2_6_5 := CFDLean.JST1.Proofs.p2_6_5
example : CFDLean.JST1.Spec.P2_6_5b := CFDLean.JST1.Proofs.p2_6_5b
example : CFDLean.JST1.Spec.P2_6_6 := CFDLean.JST1.Proofs.p2_6_6
example : CFDLean.JST1.Spec.P2_6_7 := CFDLean.JST1.Proofs.p2_6_7
example : CFDLean.JST1.Spec.P2_7_1 := CFDLean.JST1.Proofs.p2_7_1
example : CFDLean.JST1.Spec.P2_7_2 := CFDLean.JST1.Proofs.p2_7_2
example : CFDLean.JST1.Spec.P2_7_3 := CFDLean.JST1.Proofs.p2_7_3
example : CFDLean.JST1.Spec.P2_7_4 := CFDLean.JST1.Proofs.p2_7_4
example : CFDLean.JST1.Spec.P2_8_0 := CFDLean.JST1.Proofs.p2_8_0
example : CFDLean.JST1.Spec.P2_8_1 := CFDLean.JST1.Proofs.p2_8_1
example : CFDLean.JST1.Spec.P2_8_2 := CFDLean.JST1.Proofs.p2_8_2
example : CFDLean.JST1.Spec.P2_8_3 := CFDLean.JST1.Proofs.p2_8_3
example : CFDLean.JST1.Spec.P2_8_4 := CFDLean.JST1.Proofs.p2_8_4
example : CFDLean.JST1.Spec.P2_8_5 := CFDLean.JST1.Proofs.p2_8_5
example : CFDLean.JST1.Spec.P2_8_6 := CFDLean.JST1.Proofs.p2_8_6
example : CFDLean.JST1.Spec.P2_9_0 := CFDLean.JST1.Proofs.p2_9_0
example : CFDLean.JST1.Spec.P2_9_1 := CFDLean.JST1.Proofs.p2_9_1
example : CFDLean.JST1.Spec.P2_9_2 := CFDLean.JST1.Proofs.p2_9_2
example : CFDLean.JST1.Spec.P2_9_3 := CFDLean.JST1.Proofs.p2_9_3
example : CFDLean.JST1.Spec.P2_9_4 := CFDLean.JST1.Proofs.p2_9_4
example : CFDLean.JST1.Spec.P2_10_1 := CFDLean.JST1.Proofs.p2_10_1
example : CFDLean.JST1.Spec.P2_10_2 := CFDLean.JST1.Proofs.p2_10_2
example : CFDLean.JST1.Spec.P2_10_3 := CFDLean.JST1.Proofs.p2_10_3
example : CFDLean.JST1.Spec.P2_10_4 := CFDLean.JST1.Proofs.p2_10_4
example : CFDLean.JST1.Spec.P2_10_5 := CFDLean.JST1.Proofs.p2_10_5
example : CFDLean.JST1.Spec.P2_10_6 := CFDLean.JST1.Proofs.p2_10_6
example : CFDLean.JST1.Spec.P2_10_7 := CFDLean.JST1.Proofs.p2_10_7
example : CFDLean.JST1.Spec.P2_10_8 := CFDLean.JST1.Proofs.p2_10_8
example : CFDLean.JST1.Spec.P2_8_0b := CFDLean.JST1.Proofs.p2_8_0b
example : CFDLean.JST1.Spec.P2_9_2b := CFDLean.JST1.Proofs.p2_9_2b
example : CFDLean.JST1.Spec.P2_10_8b := CFDLean.JST1.Proofs.p2_10_8b
example : CFDLean.JST1.Spec.P2_10_8c := CFDLean.JST1.Proofs.p2_10_8c
example : CFDLean.JST1.Spec.P3_11_1 := CFDLean.JST1.Proofs.p3_11_1
example : CFDLean.JST1.Spec.P3_11_2 := CFDLean.JST1.Proofs.p3_11_2
example : CFDLean.JST1.Spec.P3_11_3 := CFDLean.JST1.Proofs.p3_11_3
example : CFDLean.JST1.Spec.P3_12_1 := CFDLean.JST1.Proofs.p3_12_1
example : CFDLean.JST1.Spec.P3_12_2 := CFDLean.JST1.Proofs.p3_12_2
example : CFDLean.JST1.Spec.P3_12_3 := CFDLean.JST1.Proofs.p3_12_3
example : CFDLean.JST1.Spec.P3_12_4 := CFDLean.JST1.Proofs.p3_12_4
example : CFDLean.JST1.Spec.P3_12_5 := CFDLean.JST1.Proofs.p3_12_5
example : CFDLean.JST1.Spec.P3_13_1 := CFDLean.JST1.Proofs.p3_13_1
example : CFDLean.JST1.Spec.P3_13_2 := CFDLean.JST1.Proofs.p3_13_2
example : CFDLean.JST1.Spec.P3_11_2b := CFDLean.JST1.Proofs.p3_11_2b
example : CFDLean.JST1.Spec.P3_11_4 := CFDLean.JST1.Proofs.p3_11_4
example : CFDLean.JST1.Spec.P3_11_4b := CFDLean.JST1.Proofs.p3_11_4b
example : CFDLean.JST1.Spec.P3_11_5 := CFDLean.JST1.Proofs.p3_11_5
example : CFDLean.JST1.Spec.P3_11_6 := CFDLean.JST1.Proofs.p3_11_6
example : CFDLean.JST1.Spec.P3_14_1 := CFDLean.JST1.Proofs.p3_14_1
example : CFDLean.JST1.Spec.P3_14_2 := CFDLean.JST1.Proofs.p3_14_2
example : CFDLean.JST1.Spec.P3_14_3 := CFDLean.JST1.Proofs.p3_14_3
example : CFDLean.JST1.Spec.P3_11_7 := CFDLean.JST1.Proofs.p3_11_7
example : CFDLean.JST1.Spec.P3_11_8 := CFDLean.JST1.Proofs.p3_11_8
example : CFDLean.JST1.Spec.P4_15_1 := CFDLean.JST1.Proofs.p4_15_1
example : CFDLean.JST1.Spec.P4_15_2 := CFDLean.JST1.Proofs.p4_15_2
example : CFDLean.JST1.Spec.P4_15_3 := CFDLean.JST1.Proofs.p4_15_3
example : CFDLean.JST1.Spec.P4_15_4 := CFDLean.JST1.Proofs.p4_15_4
example : CFDLean.JST1.Spec.P4_15_5 := CFDLean.JST1.Proofs.p4_15_5
example : CFDLean.JST1.Spec.P4_15_6 := CFDLean.JST1.Proofs.p4_15_6
example : CFDLean.JST1.Spec.P4_16_1 := CFDLean.JST1.Proofs.p4_16_1
example : CFDLean.JST1.Spec.P4_16_2 := CFDLean.JST1.Proofs.p4_16_2
example : CFDLean.JST1.Spec.P4_16_3 := CFDLean.JST1.Proofs.p4_16_3
example : CFDLean.JST1.Spec.P4_16_4 := CFDLean.JST1.Proofs.p4_16_4
example : CFDLean.JST1.Spec.P4_17_1 := CFDLean.JST1.Proofs.p4_17_1
example : CFDLean.JST1.Spec.P4_18_1 := CFDLean.JST1.Proofs.p4_18_1
example : CFDLean.JST1.Spec.P4_18_2 := CFDLean.JST1.Proofs.p4_18_2
example : CFDLean.JST1.Spec.P5_19_1 := CFDLean.JST1.Proofs.p5_19_1
example : CFDLean.JST1.Spec.P5_19_2 := CFDLean.JST1.Proofs.p5_19_2
example : CFDLean.JST1.Spec.P5_19_3 := CFDLean.JST1.Proofs.p5_19_3
example : CFDLean.JST1.Spec.P5_20_1 := CFDLean.JST1.Proofs.p5_20_1
example : CFDLean.JST1.Spec.P5_20_2 := CFDLean.JST1.Proofs.p5_20_2
example : CFDLean.JST1.Spec.P5_20_3 := CFDLean.JST1.Proofs.p5_20_3
example : CFDLean.JST1.Spec.P5_20_4 := CFDLean.JST1.Proofs.p5_20_4
example : CFDLean.JST1.Spec.P6_21_1 := CFDLean.JST1.Proofs.p6_21_1
example : CFDLean.JST1.Spec.P6_21_2 := CFDLean.JST1.Proofs.p6_21_2
example : CFDLean.JST1.Spec.P6_21_3 := CFDLean.JST1.Proofs.p6_21_3
example : CFDLean.JST1.Spec.P7_22_1 := CFDLean.JST1.Proofs.p7_22_1
example : CFDLean.JST1.Spec.P7_22_2 := CFDLean.JST1.Proofs.p7_22_2
example : CFDLean.JST1.Spec.P7_22_3 := CFDLean.JST1.Proofs.p7_22_3
example : CFDLean.JST1.Spec.P7_22_4 := CFDLean.JST1.Proofs.p7_22_4
example : CFDLean.JST1.Spec.P8_23_1 := CFDLean.JST1.Proofs.p8_23_1
example : CFDLean.JST1.Spec.P8_23_2 := CFDLean.JST1.Proofs.p8_23_2
