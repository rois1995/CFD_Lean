# U3 · E1I-B Burgers interval kernel pin amendment proposal

**Decision requested.** Freeze the shared first-order periodic Burgers Forward
Euler and SSPRK3 bindings of the accepted [E1I-B interval certificate](E1I-B-results.json).
This follows the [U3 plan](KERNEL-UNIFY-proposal.md#u3-pin-amendments) and the
[accepted E1M binding](../reviews/KERNEL-UNIFY/U3-E1M-Acceptance.md). The certificate
retains a decoded initial enclosure, bounds at each prefix and the first failure
and step number when a trace is rejected. E1I-M keeps its separate limiter scope.

## Principles compliance

- Apply [Principles §§1–2 and 11](../roadmap/PRINCIPLES.md#1-the-trusted-object-is-the-formal-statement-and-checked-proof)
  and [Sequencing §13](../roadmap/SEQUENCING.md#13-e1--machine-arithmetic). Relate the
  shared Float, interval and exact-real backends to the accepted transition at
  the same decoded inputs and timestep. Keep the existing outward rounding,
  resource and budget checks, and exact-real enclosure type.
- Apply [Principles §§7, 10 and 17](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable)
  and [Sequencing §5](../roadmap/SEQUENCING.md#5-extensible-pde--physical-model-capability-architecture).
  Reuse the shared periodic stencil, ordered Forward Euler update and SSPRK3
  tableau. Retain the interval backend's total maximum hull for Rusanov speeds,
  its error propagation through stage evaluations, and the same recorded
  timestep for all three Forward Euler evaluations within each SSPRK3 step.
- Apply [Principles §§12, 14 and 18](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added)
  and [Sequencing §14](../roadmap/SEQUENCING.md#14-run-provenance-output-and-deterministic-reference-mode).
  Reproduce native words and exact normalized intervals, record checker costs as
  observations and archive the independent replay. Retain the assumptions of
  faithful compiled execution, agreement with Float.Model, faithful word
  recovery and accurate build provenance.

## Inherited revisions and pins

The [independent acceptance](../reviews/E1I-B/Acceptance.md) names the frozen
proposal and oracle `6a624a64c19bc6834c6426ead27ae59a2c4d20b0`, reviewed
implementation `ea3af6aeb1d82021649276f7d2e53d26e4b1dbed`, and kernel snapshot
`e15de8b9f8281032fd24206ff04305270f847b8e`. Preserve E1I-B-1 through E1I-B-4,
their original bindings, all 20 declaration types, the accepted replay and the
earlier U3 ledger, source and type checks. Keep the pinned proposal, oracle,
kernel, comparison and decoder dependencies in the inherited result map.

The replacement starts from `327d3fc93914c2ba0e51edee209655612162ec77`. Pin the
active shared step and the indexed and tableau dependencies, the frozen inherited
source sets, the toolchain, and these proposal-base sources.

| Path | SHA-256 at the proposal base |
| --- | --- |
| `CFDLean/Exec/E1/DyadicInterval.lean` | `17741b8c3fb0e8b3f94f5ed80cedee383cfdd806a84ad1d910b2a9f668f9d4b7` |
| `CFDLean/Exec/E1/IntervalKernel.lean` | `42df3e3eba72b7ffd8aa3d9fa5936dec70fae3e987c2d01bfb321770f9944dc7` |
| `CFDLean/Exec/E1/IntervalTrajectory.lean` | `5cc0c1cfa2d5d5d69ea4595c42cc76d8c588463a3f39a9573538b625d36f996f` |
| `benchmarks/E1IntervalReplay.lean` | `90aad88aee51eef2c3abe7e0f094bd4544bf5db0790b6bc940c0a7ba6d64eb35` |
| `benchmarks/ReviewCases/e1i_burgers_oracle.py` | `e64a9f9778a00c2ffae51551db9cd84b0f28509075166d1e3b360ecfb5756843` |

## Active binding and statement

Add the following definitions in `CFDLean/Exec/E1/SharedInterval.lean`, in namespace
`CFDLean.Exec.E1.Interval`, with `CFDLean.Exec` and
`CFDLean.Exec.FV1D.Compatibility` open.

```lean
def Method.sharedStep {σ : Type} [Scalar σ] (method : Method) (dx dt : σ)
    (old : Array σ) : Array σ :=
  runLegacySchedule (match method with
    | .forwardEuler => .forwardEuler
    | .ssprk3 => .ssprk3) (uniformBurgersFirstOrder dx dt) axpby old

def sharedBurgersAdapter (method : Method) (p : Nat) (dx : Float) (x : ℚ) : Adapter where
  native := method.sharedStep dx
  enclose := fun dt box => do
    let xBox ← singleton x
    let tBox ← singleton dt
    collect (method.sharedStep (Eval.mk (p := p) (.ok xBox)) (Eval.mk (.ok tBox))
      (box.map (fun i => Eval.mk (.ok i))))

noncomputable def sharedBurgersExact (method : Method) (x dt : ℚ) (state : Array ℝ) : Array ℝ :=
  method.sharedStep (x : ℝ) (dt : ℝ) state

def checkSharedBurgers (method : Method) (p count : Nat) (limits : Limits) (dx : Float)
    (initial : Array Float) (steps : Array Step) : Except Rejection (List Summary) := do
  let checked : Except Rejection ℚ := match decode dx with
    | .error e => .error ⟨e, 0⟩
    | .ok x =>
      if x ≤ 0 then .error ⟨.invalidParameters, 0⟩
      else if method = .ssprk3 ∧ E1.SSPRK3.kernelCoefficientWords ≠ E1.SSPRK3.coefficientWords then
        .error ⟨.wordBinding, 0⟩
      else .ok x
  let x ← checked
  check (sharedBurgersAdapter method p dx x) p count limits initial steps
```

Derive `Method.sharedStep_eq` for every `Scalar` from `eulerStepArray_eqGeneric`,
`runAutonomous_fe` and `ssprk3StepArray_eqTableau`. Use the equality on
`Float`, `Eval p` and ℝ to identify the native, interval and exact transitions.
The interval adapter preserves the same `Except Failure` result, including
stage errors and the order in which the checker reports a rejection.

Compile `Method.sharedStep` through a proved
`@[csimp] Method.sharedStep_compiled` equality to the same schedule with indexed
first-order assembly. Use `advanceIndexedProfile` for the `.uniformBurgers`
profile and `advanceIndexedProfile_get` for equality of the resulting arrays.
The indexed path serves both native Float execution and interval evaluation.
It uses the first-order stencil and profile, independently of E1M's
limiter-specific compiler lemma. The logical definition remains the shared schedule above.

Prove `sharedBurgersAdapter_eq`, `sharedBurgersExact_eq`, and
`checkSharedBurgers_eq` against their accepted counterparts. The checker
equality covers all results in `Except Rejection (List Summary)`. Transport
`checkBurgers_sound` to the following statement.

```lean
theorem checkSharedBurgers_sound {method : Method} {p count : Nat} {limits : Limits} {dx : Float}
    {initial : Array Float} {steps : Array Step} {reports : List Summary}
    (accepted : checkSharedBurgers method p count limits dx initial steps = .ok reports) :
    ∃ x : ℚ, E1.value dx = some x ∧ 0 < x ∧
      ∃ (exactInitial : Array ℝ) (box : Array Dyadic) (rest : List Summary),
        ArrayRel (fun w r => ∃ q : ℚ, E1.value w = some q ∧ (q : ℝ) = r) initial exactInitial ∧
        Enclosed box exactInitial ∧
        (∀ i (hi : i < box.size), box[i].lo = box[i].hi) ∧ reports = ⟨0, 0⟩ :: rest ∧
        TraceSound (sharedBurgersAdapter method p dx x) (sharedBurgersExact method x)
          limits initial exactInitial box steps.toList rest
```

## Acceptance gates

1. Check the step, compiler, adapter and checker equalities and the new
   soundness theorem in Lean. Give the soundness theorem its own raw-type pin
   and bind it in `specifications/KERNEL-UNIFY-U3-E1I-B-results.json`. Check the
   exact additive import and executable entries against the earlier U3 blobs
   and pin the resulting entry points. Keep the inherited E1I-B declarations
   and the earlier U3 checks.
2. Build `e1IntervalReplay` and the separate `e1SharedIntervalReplay` from
   `benchmarks/E1SharedIntervalReplay.lean` on the same runner. Run the independent
   oracle. Match every successor word, interval width, per-cell bound and
   weighted L¹ comparison at every short FE and SSPRK3 prefix. Retain the
   accepted E1P/E1S comparisons and exact-rational enclosure checks. Use both
   checkers on the same observations and require identical successful summaries
   and identical rejection reasons and step indices. Retain the near-sonic,
   plateau, signed-zero, width-growth, nonfinite, word-binding, shape, invalid
   parameter, resource-limit, and absorbing arithmetic error controls.
3. Repeat the accepted 12 cost traces at 64, 512 and 4,096 cells, precisions
   64 and 80, and the original step counts. Match the archived numerical widths
   and bounds, acceptance and legacy words. Record costs as observations.
4. Record the frozen proposal, replacement source revision, exact dependency
   and toolchain digests in `specifications/KERNEL-UNIFY-U3-E1I-B-bindings.json`.
   Archive commands, executable digests, normalized words and reduced rational
   summaries, independent oracle observations, rejection outcomes and costs
   in `evidence/E1/u3-shared-interval-burgers-native-replay.json`. The verifier
   checks the normalized compiled and oracle observations. Require green
   Integration and Documentation CI and independent review at the exact
   replacement head before accepting the binding.
