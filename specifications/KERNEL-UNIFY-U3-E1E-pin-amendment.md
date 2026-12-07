# U3 · E1E audited Euler interval binding proposal

**Decision requested.** Freeze the shared binding of the accepted E1E certificate
for first-order uniform periodic Euler Rusanov with Forward Euler and SSPRK3.
The proposal base is `3c7389a0ef8ce65e1f4d4bf0f838330ffbb44bbc`.
[U3 plan](KERNEL-UNIFY-proposal.md#u3-pin-amendments) ·
[E1I-M predecessor acceptance](../reviews/KERNEL-UNIFY/U3-E1I-M-Acceptance.md) ·
[E1E result map](E1E-results.json)

## Principles compliance

- Reuse the periodic mesh, first-order reconstruction, conserved three-component
  lift, Euler model and ordered Rusanov profile. Carry the accepted lift through
  `eulerFirstOrderGather_eqProfile` and `eulerForwardEuler_eqGeneric`.
  Carry the same arithmetic to indexed storage through
  `FV.Periodic1D.advanceIndexedProfile_get` and the existing `.fv1d` profile.
  The profile retains the outgoing-minus-incoming gather and the legacy FE
  operation order, including both incidences on a singleton periodic grid.
  [Principles §§7, 10, 17–18](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable) ·
  [Sequencing §5](../roadmap/SEQUENCING.md#5-extensible-pde--physical-model-capability-architecture)
- Keep the first-order trace selector Boolean fixed to `true` in the
  certificate path as in E1E. The physical admissibility hook is the existing
  `u.mapM (auditEulerState gamma)` on each actual FE input, in array order.
  Transport `eulerStage_admissible` through full stage equality so the caller
  retains its premise and obtains the same density and pressure floors.
  Reuse `storeEuler` around every audited FE output and both SSPRK3 blends.
  Use `FV.ssprk3Tableau_autonomousM` to identify the full effectful schedule.
  [Principles §§1–2 and 11](../roadmap/PRINCIPLES.md#1-the-trusted-object-is-the-formal-statement-and-checked-proof)
- Compare captured binary64 words, whole interval summaries and first rejection
  reasons and prefixes. Retain the checked square root, the original exact-real
  discrepancy bounds and the case-only provenance boundary.
  [Principles §§12 and 14](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added) ·
  [Sequencing §13](../roadmap/SEQUENCING.md#13-e1--machine-arithmetic)

## Claims and hypotheses

The certificate retains precision 80, positive margins of `2^-24` at the
accepted parameter and state checks, `1 ≤ N ≤ 1024`, `1 ≤ K ≤ 256` and
`3·N·K ≤ 262144`. It keeps the original parameter and coefficient word checks,
finite-word decoding, exact input singleton construction, width and component
discrepancy budgets, endpoint cap and first-failure order. The exact reference
uses decoded uniform width, gamma and recorded timestep words. The scope
continues to exclude SSPRK2, reconstructed Euler traces, nonuniform meshes,
other models and a physical-time or continuum error claim. The machine claims
retain the assumptions of faithful compiled execution, Float.Model agreement,
faithful word recovery and accurate provenance.
[Accepted E1E scope and assumptions](../reviews/E1E/Acceptance.md)

## Executable crosswalk and pins

Append the new stage definitions and proofs inside the existing namespace of
`CFDLean/Exec/E1/EulerInterval.lean`, adding the import of
`CFDLean.Exec.FV.EulerCompatibility`. Append the shared adapter, reference and
checker inside the existing namespace of
`CFDLean/Exec/E1/EulerIntervalTrajectory.lean`. These locations reuse the local
interval numeral instance, private `storeEuler` and private `eulerSetup`.
Verify the original bytes of both modules up to the exact additions. Preserve
the old entry points, theorem types and private guards. The production driver
continues to call the accepted checker. The shared binding has a separate
native replay target `e1SharedEulerIntervalReplay` in
`benchmarks/E1SharedEulerIntervalReplay.lean`.

Define `sharedEulerFE` using `eulerFirstOrderProfile` with uniform widths and
the accepted Euler model. Its generic equality to
`eulerForwardEuler .firstOrder (.uniform dx)` carries the same `valid` argument
and square root. Propose a `@[csimp] sharedEulerFE_compiled` that selects
`FV.Internal.advanceIndexedProfile .fv1d` with `eulerProfileModel`,
`FV.conservedComponents α 3`, `FV.firstOrder`, singleton stencils and
`FV.Internal.rusanovProfile .fv1d`. Prove equality through
`advanceIndexedProfile_get` using the existing lift, transfer and residual layers. The Float and interval stages use this compiled path. The exact
reference uses the logical step. Define `sharedEulerStep` with
`runLegacySchedule method.eulerIntegrator` and `eulerBlend`. Identify it with
`eulerStep` through `eulerStep_eqGeneric`. The two generic comparison
theorems use `Scalar`, `ScalarSign` and `[∀ n, OfNat α n]`, as required by
the accepted compatibility statements.

The following definitions use the existing `FV1D` names in scope and
`p : Nat` in namespace `CFDLean.Exec.E1.Interval`.

```lean
def sharedEulerStage (dx gamma dt : Eval p) (u : Array (EulerState (Eval p))) :
    Except Failure (Array (EulerState (Eval p))) := do
  let _ ← u.mapM (auditEulerState gamma)
  pure (storeEuler (sharedEulerFE dx gamma evalSqrt (fun _ => true) dt u))

def sharedAuditedEulerStep (method : Method) (dx gamma dt : Eval p)
    (u : Array (EulerState (Eval p))) : Except Failure (Array (EulerState (Eval p))) :=
  let tab := match method with
    | .forwardEuler => FV.feTableau
    | .ssprk3 => FV.ssprk3Tableau (@Zero.zero (Eval p) Scalar.toZero)
  FV.runTableau tab (T := Unit) (fun _ _ _ => ())
    (fun _ _ _ => sharedEulerStage dx gamma dt)
    (fun _ a v b w => pure (storeEuler (eulerBlend a v b w))) () () u
```

The tableau callbacks ignore stage time for autonomous evaluation and use
the same recorded `dt` each time. Prove `sharedEulerStage_eq` against
`eulerStage` for the whole `Except Failure` result. In the shared adapter,
use the accepted `packEuler` and `unpackEuler`, singleton construction and
`collect`. Change its evaluator from `auditedEulerStep` to
`sharedAuditedEulerStep`, and its Float and ℝ steps to `sharedEulerStep`.
Apply the existing `eulerSetup` and `check` to form `checkSharedEuler`.
Prove adapter, exact reference and full checker equalities to
`eulerAdapter`, `eulerExact` and `checkEuler`. The setup retains the
original checks of the state shape, resource limit, coefficient words,
decoded parameters and all checker controls.

Pin the following four theorem types separately. The first three live in
`EulerInterval.lean` and the last in `EulerIntervalTrajectory.lean`. Bind
them in `specifications/KERNEL-UNIFY-U3-E1E-results.json` as
`U3-E1E-A`, `U3-E1E-D`, `U3-E1E-F` and `U3-E1E-B`, respectively.

```lean
theorem sharedAuditedEulerStep_eq (method : Method) (dx gamma dt : Eval p)
    (u : Array (EulerState (Eval p))) :
    sharedAuditedEulerStep method dx gamma dt u = auditedEulerStep method dx gamma dt u

theorem sharedEulerStage_admissible {dx gamma dt : Eval p} {g : ℝ}
    {u out : Array (EulerState (Eval p))} {v : Array (EulerState ℝ)}
    (hg : gamma.Fits g) (h : ArrayRel EulerFits u v) (done : sharedEulerStage dx gamma dt u = .ok out) :
    ∀ i (hi : i < v.size), (eulerMargin : ℝ) ≤ v[i] 0 ∧
      (eulerMargin : ℝ) ≤ pressure 1 Scalar.two g v[i]

theorem sharedAuditedEulerStep_fits {method : Method} {dx gamma dt : Eval p} {x g t : ℝ}
    {u out : Array (EulerState (Eval p))} {v : Array (EulerState ℝ)}
    (hdx : dx.Fits x) (hg : gamma.Fits g) (hdt : dt.Fits t) (h : ArrayRel EulerFits u v)
    (done : sharedAuditedEulerStep method dx gamma dt u = .ok out) :
    ArrayRel EulerFits out (sharedEulerStep method x g Real.sqrt t v)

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
        limits initial initialState box steps.toList rest
```

The [independent acceptance](../reviews/E1E/Acceptance.md) names the E1E freeze
`aff45e8749c0068c22e80e5b5c8e348fff3dad29`, reviewed head
`65a67bed860a1a564561aae0314bfbe279c55149` and kernel and driver baseline
`1cc3a42f38a24d7f77d655106a185441ac805ace`. Keep E1E-1 through E1E-4, their
14 theorem types, the original result map, accepted driver and evidence, and
all earlier U3 pins. Retain the original kernel and interval source digests
and Lean Float, Float.Model and square-root source pins from the E1E result
map. Pin the earlier U3 dependency set, the following proposal-base inputs
and the additive replacement sources.

| Path | SHA-256 at the proposal base |
| --- | --- |
| `CFDLean/Exec/E1/EulerInterval.lean` | `c4717efb9d8a777833a35c51c3407dc3d459046b6acdbf0b8a1ebf5ce714a122` |
| `CFDLean/Exec/E1/EulerIntervalTrajectory.lean` | `7d506a8b879a54721931242dbbb17caf64062ed5e3b82e4d7d4c33bd4ca7625a` |
| `CFDLean/Exec/FV/EulerCompatibility.lean` | `1bfee7118c998bb8314776051acc49f10ba7e5272f960fea2780018db2200f10` |
| `CFDLean/Exec/FV/Periodic1D.lean` | `b8da5fa3c18a990bda46285c5eb2b29a82b3487873e2d5d02319b44a61f02678` |
| `CFDLean/Exec/FV/Tableau.lean` | `0c609a7f04c483bd3965ead4c4c1eae958312c4eabfa02f660ee93422cf2fca8` |
| `benchmarks/E1EulerIntervalReplay.lean` | `d0d57b413f70498ba954b152656856ae4e1dff065f5808d6ada795b07d5181c9` |
| `benchmarks/ReviewCases/e1e_euler_oracle.py` | `70cd8dff3d779780c837b8d6f1278139b0b57b3631d97f1cc58b8427094ede97` |
| `benchmarks/ReviewCases/e1e_driver_replay.py` | `ac3efb4003454d4b82b6b95d3395a4b360a82744458af7b61c73110bd4f21b57` |
| `benchmarks/ReviewCases/e1im_case_fixtures.py` | `8156d96900c99e1eb152dc247a510d0aad3924153c9dc94dd9af0ffc60c7617b` |
| `benchmarks/ReviewCases/e1m_limiter_oracle.py` | `a802765874dd4cde36c046b649156bc044fef50dc647d6514fc452aab3c34604` |
| `FVMain.lean` | `a0f45e32aed3ea13c029dba7f959e1777fea779ef47f6435f923eab414f2443b` |
| `FV1DUnifiedDriver.lean` | `27f6ea9ef6b07970154bc543c2df6996f4b1f50985ef6d8acbc1f6ebe5c17f1f` |
| `FV1DDriverStages.lean` | `f176cb7193e1009009d716a73261148054979958ca4e16c525fac80188c284ae` |
| `RunOutput.lean` | `2079e6ca006437d1b4fd87c22babbb16755ac827c4c04c1626470e6e75e33d1a` |
| `CaseFile.lean` | `82dcffa4f70a1dd8a6ef9b08f0073872ff03a30d45c2e2c827889d3254945af7` |
| `CaseFile/Schema.lean` | `39363759112e7717896dbab8f100b3dce6f497fda47963c9445341028170b189` |
| `CaseFile/Mesh.lean` | `ce3b364ea65436eb03523efe2e3404e0a167967260fa98a1f72cadf922928f27` |
| `CaseFile/Sample.lean` | `dbc1c4ede309099ff92ef9aa40d1e879f1c8d85fc581070af47789a42bbb427f` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lake-manifest.json` | `15607fa372b965d83bd80517c694e8dddf7ea9841212572e828ca8814c9f0f06` |

## Acceptance checks

1. Check the indexed FE equality, complete audited stage and trajectory equality,
   public stage admissibility, enclosure, adapter and exact reference,
   exact complete checker result and soundness in Lean. Keep both FE outputs
   before the first SSPRK3 blend, the blend itself, the next FE output and the
   final blend in their original order. Check that the compiled path uses
   indexed evaluation and that inherited pins and entry points remain valid.
2. Run the legacy and shared executables with the independent E1E oracle. Compare
   original and shared native words, accepted summaries and first rejection
   reasons and prefixes. Retain the exact rational, constant, alternating,
   checked-root, pressure box, near-vacuum, adverse intermediate stage,
   tampered and nonfinite word controls. Retain all six density-wave
   qualification rows, including width-budget rejections at FE prefix 19 and
   SSPRK3 prefix 11. Record empirical checker timings for both paths and each
   runner context.
3. Rerun the pinned driver script on all eleven generated cases and four scope
   exclusions. Replay each in-scope trace through both checkers using the
   manifest's gamma, mesh width, planning and stop CFL, initial and per-step
   binary64 words, budgets and count. Compare accepted component bounds with
   the independent oracle and reproduce first rejections. Preserve option
   pairing, provenance validation, recorded-step coverage, original scope
   reasons and the normalized E1, E1S and E1I-M payload byte comparison with
   the pinned driver.
4. Bind the freeze revision, replacement source revision, exact dependency and
   toolchain digests in `specifications/KERNEL-UNIFY-U3-E1E-bindings.json`.
   Archive native words and rational summaries, driver outcomes, build and
   replay commands, executable digests and independent oracle observations in
   `evidence/E1/u3-shared-euler-interval-native-replay.json`. Verify the archive
   and check green Integration and Documentation CI and independent review
   at the exact replacement head before recording acceptance.
