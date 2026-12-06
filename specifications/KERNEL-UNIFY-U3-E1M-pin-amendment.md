# U3 · E1M limiter kernel pin amendment proposal

**Decision requested.** Freeze the shared uniform periodic Burgers Forward Euler
binding of the accepted [E1M limiter certificate](E1M-results.json), following the
[U3 plan](KERNEL-UNIFY-proposal.md#u3-pin-amendments) and the accepted
[U3 E1S binding](../reviews/KERNEL-UNIFY/U3-E1S-Acceptance.md). The scope is one
step for each of the six E0c limiters with an independently supplied absolute
per-cell budget. The E1I interval trajectory certificates retain their separate
scopes.

## Principles compliance

- Apply [Principles §§1–2 and 11](../roadmap/PRINCIPLES.md#1-the-trusted-object-is-the-formal-statement-and-checked-proof)
  and [Sequencing §13](../roadmap/SEQUENCING.md#13-e1--machine-arithmetic). Bind
  observed binary64 words to the shared Float step. Compare the decoded values
  to the shared rational step and use the accepted cast witness for the
  exact-real result at each cell.
- Apply [Principles §§7, 10 and 17](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable)
  and [Sequencing §5](../roadmap/SEQUENCING.md#5-extensible-pde--physical-model-capability-architecture).
  Reuse the shared periodic stencil, limiter slope, traces, Rusanov flux, and
  Forward Euler schedule. Use the existing decoder and pointwise comparator at
  the accepted domain, including the original word and budget checks.
- Apply [Principles §§12, 14 and 18](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added)
  and [Sequencing §14](../roadmap/SEQUENCING.md#14-run-provenance-output-and-deterministic-reference-mode).
  Reproduce the legacy replay and independent oracle, including signed zero and
  observed underflow branch differences. Retain the assumptions of faithful
  compiled execution, agreement with Float.Model including word recovery, and
  faithful build provenance.

## Inherited revisions and pins

The [independent acceptance](../reviews/E1M/Acceptance.md) names the frozen
proposal and oracle `8b5dee59343479c6f548db53d366d210071b3dd3`, the kernel snapshot
`afa398913c04022eb816566533ada8e40fc6c930`, the reviewed implementation
`4729025f7b72f7cfa660e0fa0a8d1d04dd2c73bd`, and the reconciled implementation head
`7cf1e79c72e1b1dbd3bc43fa83abc7beb160c5eb`. Preserve the original E1M result
map, proposal and oracle revision checks, the kernel and inherited E1 source
hashes, the three E1M theorem types, and the historical native replay. Keep the
prior U3 ledger, source and type checks.

The replacement starts from `4a8b07d3d4d47fd7cbd8934e883da816b3b1e9a1`.
The new ledger binds the active shared step, the inherited E1M kernel and E1
dependencies from their frozen result map, the previously pinned shared kernel
and toolchain, and these exact proposal-base files.

| Path | SHA-256 at the proposal base |
| --- | --- |
| `CFDLean/Exec/E1/Limiter.lean` | `bac137464591bd677acae0b6aff170b1ba9af295d3afe7277443c64313caf9dc` |
| `CFDLean/Exec/E1/LimiterChecker.lean` | `66eb4b6da8948bfb1069612b22f15c16fe2051ec473a7b8e01132144cd62d8c1` |
| `benchmarks/E1LimiterReplay.lean` | `3646dfbd3f70a4723e8d86bdcc6d12b85b41421d557c7ec0abb19ebc974c7f28` |
| `benchmarks/ReviewCases/e1m_limiter_oracle.py` | `a802765874dd4cde36c046b649156bc044fef50dc647d6514fc452aab3c34604` |

## Active binding and statement

Add the following definitions in `CFDLean/Exec/E1/SharedLimiter.lean`, in namespace
`CFDLean.Exec.E1.E1M`, with `CFDLean.Exec` and
`CFDLean.Exec.FV1D.Compatibility` open.

```lean
def sharedLimiterStep {α : Type} [Scalar α] [ScalarSign α] (L : Limiter)
    (dx dt : α) (u : Array α) : Array α :=
  runLegacySchedule .forwardEuler (uniformBurgersMUSCL (limiterSlope L) dx dt) axpby u

def checkSharedLimiterStep (L : Limiter) (dx dt : Float) (old observed : Array Float)
    (budget : ℚ) : Bool :=
  match value dx, value dt, old.mapM value with
  | some x, some t, some qs =>
    decide (0 < old.size ∧ 0 < x ∧ 0 ≤ t ∧ 0 ≤ budget) &&
      decide (observed.map Float.toBits = (sharedLimiterStep L dx dt old).map Float.toBits) &&
      compareCells budget observed (sharedLimiterStep L x t qs)
  | _, _, _ => false
```

Derive `sharedLimiterStep_eq` for all scalar backends in the definition by
combining `runAutonomous_fe` and `limiterEulerStepArray_eqGeneric`. The latter
identifies the full arrays and preserves reconstruction, traces, flux and
arithmetic order. Transport the accepted rational-to-real cast using this
equality on ℚ and ℝ. Prove `checkSharedLimiterStep_eq` on all inputs by rewriting
both the Float word binding and the rational budget reference through the
array equality. The original checker remains the pinned reference.
The shared checker retains finite decoding, nonempty input, positive width,
nonnegative timestep and budget, exact observation words, and the same
size and per-cell comparisons. Its soundness statement is as follows.

```lean
theorem checkSharedLimiterStep_sound {L : Limiter} {dx dt : Float} {old observed : Array Float}
    {budget : ℚ} (accepted : checkSharedLimiterStep L dx dt old observed budget = true) :
    ∃ (x t : ℚ) (qs : Array ℚ),
      value dx = some x ∧ value dt = some t ∧ old.mapM value = some qs ∧
      (0 < old.size ∧ 0 < x ∧ 0 ≤ t ∧ 0 ≤ budget) ∧ observed.size = old.size ∧
      observed = sharedLimiterStep L dx dt old ∧
      ∀ i : Fin old.size, ∃ (q : ℚ) (r : ℝ),
        observed[i.val]?.bind value = some q ∧
        (sharedLimiterStep L (x : ℝ) (t : ℝ) (qs.map fun y : ℚ => (y : ℝ)))[i.val]? = some r ∧
        |(q : ℝ) - r| ≤ (budget : ℝ)
```

## Acceptance gates

1. Check the equivalence on Float, ℚ and ℝ and compose the accepted
   `checkLimiterStep_sound` with it. Bind the new soundness theorem and raw type in
   `specifications/KERNEL-UNIFY-U3-E1M-results.json`. Track the exact additive import
   and executable registration against the earlier U3 blobs and pin the resulting
   entry points. Keep the original E1M results and earlier U3 verifier checks.
2. Build the original `e1LimiterReplay` and the separate `e1SharedLimiterReplay`
   from `benchmarks/E1SharedLimiterReplay.lean` on the same runner. Compare the
   36 binary64 output words and 36 rational reference cells of the six-limiter
   rounded case against the legacy evaluator and independent oracle. Repeat the
   singleton, two-cell and signed-zero controls. Run both checkers on the same
   observations and budgets for every accepted and rejected case, including
   the originally rejected nonfinite output, malformed observations,
   nonfinite parameters or inputs, invalid width, timestep or budget, empty
   state, and opposite zero word.
3. For van Leer and van Albada, match the four words and exact reference cells
   in each underflow branch-flip case. Preserve the opposite sign-guard outcomes
   on Float and ℚ and the checker decisions at `(3/16) * 2^-540` and half that budget.
   Repeat the accepted 4,096-cell checker-cost case for each limiter and record
   the wall times as observations. The numerical and decision checks are gates.
4. Record the frozen proposal, replacement source revision, exact dependency and
   toolchain digests in `specifications/KERNEL-UNIFY-U3-E1M-bindings.json`. Store the
   commands, executable digests, normalized words and reduced rational cells,
   oracle observation and rejection outcomes in
   `evidence/E1/u3-shared-limiter-native-replay.json`. Check the normalized native
   and oracle observations against one another in the verifier. Require green
   Integration and Documentation CI and independent review at the exact
   replacement head before accepting the binding.
