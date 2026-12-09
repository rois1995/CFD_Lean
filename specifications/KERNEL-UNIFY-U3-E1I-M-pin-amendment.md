# U3 · E1I-M audited limiter interval binding proposal

**Decision requested.** Freeze the shared uniform periodic Burgers MUSCL
binding of the accepted [E1I-M interval certificate](E1I-M-results.json). This
follows the [U3 plan](KERNEL-UNIFY-proposal.md#u3-pin-amendments) and the
[accepted E1I-B binding](../reviews/KERNEL-UNIFY/U3-E1I-B-Acceptance.md).
The scope uses the six accepted E0c limiters, fixed interval precision 80,
the existing case-only evidence boundary, and the Forward Euler and SSPRK3
schedule bridge with the SSPRK2 witness retained at its accepted scope.
Each Forward Euler stage audits its own incoming enclosure and uses the
recorded timestep of that step.

## Principles compliance

- Apply [Principles §§1–2 and 11](../roadmap/PRINCIPLES.md#1-the-trusted-object-is-the-formal-statement-and-checked-proof)
  and [Sequencing §13](../roadmap/SEQUENCING.md#13-e1--machine-arithmetic). Prove
  equality of the full audited result, including errors, and transport the
  accepted enclosure hypotheses, exact-real reference and per-prefix bounds.
- Apply [Principles §§7, 10 and 17](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable)
  and [Sequencing §5](../roadmap/SEQUENCING.md#5-extensible-pde--physical-model-capability-architecture).
  Use the shared tableau with an effectful Forward Euler callback. Reuse
  `audit`, the shared E1M Forward Euler kernel, and the existing affine blend.
  Keep the interval comparison order, decoded words, fixed precision, budgets
  and resource limits of the accepted checker.
- Apply [Principles §§12, 14 and 18](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added)
  and [Sequencing §14](../roadmap/SEQUENCING.md#14-run-provenance-output-and-deterministic-reference-mode).
  Reproduce the accepted native and independent observations and replay the
  case-only driver evidence from its recorded words. Retain the assumptions of
  faithful compiled execution, agreement with Float.Model including word
  recovery, and faithful build provenance.

## Inherited revisions and pins

The [independent acceptance](../reviews/E1I-M/Acceptance.md) names the frozen
proposal and oracle `7b178be0a229b460597a247526608ed09c5519dd`, implementation
`040d7e568955800d29c7a53ce83442591e089346`, kernel and interval baseline
`4f45bbad0af866ce6d20ab509aa3ad08188985c8`, and case-only driver baseline
`f380a64a615e035c7b071a01c9c461ffe8253057`. Preserve E1I-M-1 through
E1I-M-4, their eight declaration types, the accepted E1I-B types, and all
existing verifier checks of the kernel, interval, driver-baseline and oracle
dependencies. Keep the approved `undecidedSign` constructor addition and the
pinned case generator and historical driver replay.

The replacement starts from `ac64861bf178efddc3d8d39985540fe39881d9a0`.
Pin the previous U3 dependencies, the frozen inherited source sets, the
toolchain, and the live driver and replay files at these proposal-base contents.

| Path | SHA-256 at the proposal base |
| --- | --- |
| `CFDLean/Exec/E1/IntervalLimiter.lean` | `a589a07121644c3c2e5e8bc6d19f5dfaf0324fb3fcef1eda629d3df93775c794` |
| `CFDLean/Exec/E1/SharedLimiter.lean` | `6b05adc04cc9d43b9447e6c0db60a2aab183585699a8a1a37244fb48a340b2d3` |
| `benchmarks/E1IntervalLimiterReplay.lean` | `9888c037a85491d854ead4ee2cb751d5d404c69fb53862e2a83835e584e6d5eb` |
| `benchmarks/ReviewCases/e1im_driver_replay.py` | `75d4552f6595c5c652728b7697aaf32337a031d4c96fa29c2f06f96e4733d6c6` |
| `benchmarks/ReviewCases/e1im_muscl_oracle.py` | `0ba0d9eab370b6a1bb6608ed3dc26eb5586ccb4d0767500897af155c623cd1ed` |
| `benchmarks/ReviewCases/e1im_case_fixtures.py` | `8156d96900c99e1eb152dc247a510d0aad3924153c9dc94dd9af0ffc60c7617b` |
| `FVMain.lean` | `a0f45e32aed3ea13c029dba7f959e1777fea779ef47f6435f923eab414f2443b` |
| `FV1DUnifiedDriver.lean` | `27f6ea9ef6b07970154bc543c2df6996f4b1f50985ef6d8acbc1f6ebe5c17f1f` |
| `RunOutput.lean` | `2079e6ca006437d1b4fd87c22babbb16755ac827c4c04c1626470e6e75e33d1a` |
| `CaseFile/Schema.lean` | `39363759112e7717896dbab8f100b3dce6f497fda47963c9445341028170b189` |
| `CaseFile.lean` | `82dcffa4f70a1dd8a6ef9b08f0073872ff03a30d45c2e2c827889d3254945af7` |
| `CaseFile/Mesh.lean` | `ce3b364ea65436eb03523efe2e3404e0a167967260fa98a1f72cadf922928f27` |

## Active binding and statement

Add the following definitions in `CFDLean/Exec/E1/SharedIntervalLimiter.lean`,
in namespace `CFDLean.Exec.E1.Interval`, with `CFDLean.Exec`,
`CFDLean.Exec.FV1D.Compatibility`, `CFDLean.Exec.Scalar` and
`CFDLean.Exec.FV1D.TimeIntegrator` in scope.

The effectful tableau performs the accepted `audit` on every actual Euler
stage input before evolving it. The two executable backends, Float and
`Eval p`, reuse `E1M.sharedLimiterStep_compiled` through their calls to
`E1M.sharedLimiterStep`. This evaluates the existing indexed limiter
assembly with the proven FE equality. The real reference uses the logical
shared schedule.

```lean
def sharedMusclStep {σ : Type} [Scalar σ] [ScalarSign σ] (L : Limiter)
    (method : TimeIntegrator) (dx dt : σ) (u : Array σ) : Array σ :=
  runLegacySchedule method (E1M.sharedLimiterStep L dx dt) axpby u

def sharedAuditedStep {p : Nat} (L : Limiter) (method : TimeIntegrator) (dx dt : Eval p)
    (u : Array (Eval p)) : Except Failure (Array (Eval p)) :=
  let tab := match method with
    | .forwardEuler => FV.feTableau
    | .ssprk2 => FV.ssprk2Tableau (@Zero.zero (Eval p) Scalar.toZero)
    | .ssprk3 => FV.ssprk3Tableau (@Zero.zero (Eval p) Scalar.toZero)
  FV.runTableau tab (T := Unit) (fun _ _ _ => ())
    (fun _ _ _ v => do
      let _ ← audit L v
      return E1M.sharedLimiterStep L dx dt v)
    (fun _ a v b w => pure (axpby a v b w)) () () u

def sharedMusclAdapter (L : Limiter) (method : TimeIntegrator) (dx : Float) (x : ℚ) : Adapter where
  native := sharedMusclStep L method dx
  enclose := fun dt box => do
    let xBox ← singleton x
    let tBox ← singleton dt
    let out ← sharedAuditedStep L method (Eval.mk (p := musclPrecision) (.ok xBox)) (Eval.mk (.ok tBox))
      (box.map (fun d => Eval.mk (.ok d)))
    collect out

noncomputable def sharedMusclExact (L : Limiter) (method : TimeIntegrator) (dx dt : ℚ)
    (u : Array ℝ) : Array ℝ :=
  sharedMusclStep L method (dx : ℝ) (dt : ℝ) u

def checkSharedMuscl (L : Limiter) (method : TimeIntegrator) (count : Nat) (limits : Limits)
    (dx : Float) (initial : Array Float) (steps : Array Step) : Except Rejection (List Summary) := do
  let coefficients := match method with
    | .forwardEuler => true
    | .ssprk2 => (half : Float).toBits == 0x3fe0000000000000
    | .ssprk3 => E1.SSPRK3.kernelCoefficientWords == E1.SSPRK3.coefficientWords
  let checked : Except Rejection ℚ := match decode dx with
    | .error e => .error ⟨e, 0⟩
    | .ok x =>
      if x ≤ 0 then .error ⟨.invalidParameters, 0⟩
      else if coefficients then .ok x
      else .error ⟨.wordBinding, 0⟩
  let x ← checked
  check (sharedMusclAdapter L method dx x) musclPrecision count limits initial steps
```

Derive `sharedMusclStep_eq` from the E1M FE equality, the SSPRK tableau
equalities and `burgersStep_dispatch`. Prove these two audited bindings using
the same audit and affine operands at every stage, then transport the
accepted `auditedStep_fits`. Prove `sharedMusclAdapter_eq`,
`sharedMusclExact_eq`, and `checkSharedMuscl_eq` against their accepted
counterparts. The checker equality covers the entire result, including
the first rejection reason and recorded step index.

```lean
theorem sharedAuditedStep_eq {p : Nat} (L : Limiter) (method : TimeIntegrator) (dx dt : Eval p)
    (u : Array (Eval p)) : sharedAuditedStep L method dx dt u = auditedStep L method dx dt u

theorem sharedAuditedStep_fits {p : Nat} {L : Limiter} {method : TimeIntegrator}
    {dx dt : Eval p} {x t : ℝ} {u out : Array (Eval p)} {v : Array ℝ}
    (hdx : dx.Fits x) (hdt : dt.Fits t) (h : EvalArray u v)
    (success : sharedAuditedStep L method dx dt u = .ok out) :
    EvalArray out (sharedMusclStep L method x t v)

theorem checkSharedMuscl_sound {L : Limiter} {method : TimeIntegrator} {count : Nat} {limits : Limits}
    {dx : Float} {initial : Array Float} {steps : Array Step} {reports : List Summary}
    (accepted : checkSharedMuscl L method count limits dx initial steps = .ok reports) :
    ∃ x : ℚ, E1.value dx = some x ∧ 0 < x ∧
      ∃ (exactInitial : Array ℝ) (box : Array Dyadic) (rest : List Summary),
        ArrayRel (fun w r => ∃ q : ℚ, E1.value w = some q ∧ (q : ℝ) = r) initial exactInitial ∧
        Enclosed box exactInitial ∧
        (∀ i (hi : i < box.size), box[i].lo = box[i].hi) ∧ reports = ⟨0, 0⟩ :: rest ∧
        TraceSound (sharedMusclAdapter L method dx x) (sharedMusclExact L method x) limits initial exactInitial
          box steps.toList rest
```

## Acceptance gates

1. Check the step, audited result, adapter and checker equalities and the
   enclosure and soundness statements in Lean. Give the three frozen
   theorem statements separate raw-type pins and bind them in
   `specifications/KERNEL-UNIFY-U3-E1I-M-results.json`. Check the exact
   additive import and executable entries against earlier U3 blobs and pin
   the resulting entry points. Keep all inherited result and type checks.
2. Build `e1IntervalLimiterReplay` and `e1SharedIntervalLimiterReplay` from
   `benchmarks/E1SharedIntervalLimiterReplay.lean` on the same runner. Run the
   independent oracle. Compare every recorded word and interval bound in the
   accepted signed controls for all six limiters and three schedules, and
   retain the reduced Van Albada SSPRK3 exact-reference control. Compare both
   checkers on the same observations and require equal summaries and equal
   rejection reasons and step indices. Retain the plateau, constant, guard
   transition, underflow, tampered-word and undefined-division controls.
   Preserve the historical 4,096-cell, 64-step Van Albada cost experiment and
   its opt-in replay. Its times are empirical observations.
3. Rerun the pinned case generator and the original driver replay on all 25
   fixtures. Replay the in-scope recorded cases with the shared checker from
   their own width, initial, timestep and output words and budgets. Match
   accepted maxima or the recorded first rejection and preserve the original
   out-of-scope reasons, flag pairing, case-file schema, provenance validation,
   and legacy certificate comparison. The production driver sources and
   serialized evidence format remain pinned.
4. Record the frozen proposal, replacement source revision, exact dependency
   and toolchain digests in `specifications/KERNEL-UNIFY-U3-E1I-M-bindings.json`.
   Archive commands, executable digests, normalized words and rational bounds,
   independent oracle observations, case-only driver comparison and rejection
   outcomes in `evidence/E1/u3-shared-interval-limiter-native-replay.json`.
   The verifier checks the normalized compiled and oracle observations.
   Require green Integration and Documentation CI and independent review at
   the exact replacement head before accepting the binding.
