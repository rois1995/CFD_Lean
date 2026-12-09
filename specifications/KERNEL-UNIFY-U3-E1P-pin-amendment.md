# U3 · E1P propagation kernel pin amendment proposal

**Decision requested.** Freeze the shared uniform Burgers Forward Euler binding of the
accepted [E1P propagation certificate](E1P-results.json). This is the next
[U3 amendment](KERNEL-UNIFY-proposal.md#u3-pin-amendments) after the accepted
[U3 E1 one-step binding](../reviews/KERNEL-UNIFY/U3-E1-Acceptance.md). The scope is a periodic
uniform grid, a fixed timestep, and the original decoded box, CFL, and budgets. The bound
measures arithmetic discrepancy from the exact-real discrete trajectory. SSPRK3 and the
experimental E1T checkpoint keep their separate scopes.

## Principles compliance

- Apply [Principles §§1–2 and 11](../roadmap/PRINCIPLES.md#1-the-trusted-object-is-the-formal-statement-and-checked-proof)
  and [Sequencing §13](../roadmap/SEQUENCING.md#13-e1--machine-arithmetic). Keep the original
  checker and accepted statements. Prove that acceptance identifies every successor word
  and relates every returned prefix budget to the shared exact-real evolution.
- Apply [Principles §§7, 10 and 17](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable)
  and [Sequencing §5](../roadmap/SEQUENCING.md#5-extensible-pde--physical-model-capability-architecture).
  Use the U2 full-array equality and accepted refinement and propagation theorems to
  transport the existing certificate. Keep the E1P per-cell corollary at its existing pin,
  which E1S also uses.
- Apply [Principles §§12, 14 and 18](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added)
  and [Sequencing §14](../roadmap/SEQUENCING.md#14-run-provenance-output-and-deterministic-reference-mode).
  Reproduce the accepted binary64 replay and independent oracle, archive the shared replay,
  and retain the faithful native execution and word-recovery assumptions.

## Inherited revisions and pins

The [independent acceptance](../reviews/E1P/Acceptance.md) names the frozen contract
`11bffaf02132192c537312845ee18e22a4675c49`, the reviewed implementation
`8d633f19950a7308c2e45998712153d7e631a03d`, the reconciled head
`4fe5fcfbb569fc06323a331156882f467b2759c0` and the companion word assertion
`6f33178572a77c01fd24558da961f95b1ed6253f`. Preserve the inherited verifier check against
the frozen proposal blob, result IDs, catalog bindings and checked declaration type pins,
including the E1S reference to `cell_error_le`. Retain the accepted E1P result map,
review and source evidence, and keep the U3 E1 historical and active checks enabled.

The replacement starts from `2a8e7b8d9fcedd82930e8dd72c793c4ea4549b14`. Preserve and
check the following dependencies at their proposal-base contents in the new ledger, in
addition to the shared kernel and toolchain dependencies already recorded by U3 E1.

| Path | SHA-256 at the proposal base |
| --- | --- |
| `CFDLean/Exec/E1/Propagation.lean` | `d11d62a92dbff70bce08acaf8c75f686ad73020f6d48b71d303a569228c5c836` |
| `CFDLean/Exec/E1/PropagationChecker.lean` | `8ee3156a3adc48d8c024002a1c4db1e6dc84117935237e1eb8b273e2f3aa8a9d` |
| `CFDLean/Exec/Refinement.lean` | `11c3750b4cbc3df0d4f950980cf06d31890800a5da721c3a6d47afd247ff3e60` |
| `benchmarks/E1PropagationReplay.lean` | `86c223b6dad1b7094cf9efa30577c54a1c438617d33f70a14ddca4b5424b7de0` |
| `benchmarks/ReviewCases/e1p_propagation_oracle.py` | `1658725a8bafc81c4d7b5db02c2ba2a15770a568d590c74e8aedadf8ce470623` |

## Active binding and statement

Add `CFDLean.Exec.E1.checkPropagation_shared_sound` in
`CFDLean/Exec/E1/SharedPropagation.lean`, with a new result and raw-type pin in the
U3 E1P result map. Use the existing checker and transport its word comparison by
`eulerStepArray_eqGeneric` on Float. Use the same equality on exact-real arrays with
`eulerStepArray_refines` and `run_refines` to identify the reference at every prefix,
including prefix zero. The statement below is in namespace `CFDLean.Exec.E1`, with
`CFDLean.Exec`, `CFDLean.Time` and `CFDLean.Exec.FV1D.Compatibility` open.

```lean
theorem checkPropagation_shared_sound {dx dt A : Float} {states : Array (Array Float)}
    {budgets : Array ℚ} {bounds : List ℚ}
    (accepted : checkPropagation dx dt A states budgets = some bounds) :
    ∃ (x t a : ℚ), value dx = some x ∧ value dt = some t ∧ value A = some a ∧
      (0 < x ∧ 0 ≤ t ∧ 0 ≤ a ∧ 4*a*t ≤ x) ∧
      states.size = budgets.size + 1 ∧
      (∀ j < budgets.size,
        (states[j+1]?.getD #[]).map Float.toBits =
          (uniformBurgersFirstOrder dx dt (states[j]?.getD #[])).map Float.toBits) ∧
      ∃ (nonzero : NeZero (states[0]?.getD #[]).size)
          (U : ℕ → Fin (states[0]?.getD #[]).size → ℝ),
        letI := nonzero
        ∀ k ≤ budgets.size, ∃ (qs : Array ℚ) (b : ℚ)
            (V : Fin (states[0]?.getD #[]).size → ℝ),
          (states[k]?.getD #[]).mapM value = some qs ∧
          Represents (qs.map fun q : ℚ => (q : ℝ)) (U k) ∧
          Represents (run (uniformBurgersFirstOrder (x : ℝ) (t : ℝ)) k (Array.ofFn (U 0))) V ∧
          bounds[k]? = some b ∧
          (b : ℝ) = ((states[0]?.getD #[]).size : ℝ) * (x : ℝ) *
            ∑ j ∈ Finset.range k, (budgets[j]! : ℝ) ∧
          (x : ℝ) * l1Distance (U k) V ≤ (b : ℝ)
```

The acceptance conditions still include finite parameters and states, a nonempty grid,
the common decoded box, positive width, nonnegative timestep and budgets, and
`4 * A * dt ≤ dx`. The bound starts from the decoded initial state. The original
one-step budget comparison still uses its pinned rational reference. Its correspondence
to the shared rational update follows from the same full-array equality. The
`cell_error_le` corollary continues to divide the weighted bound by the positive width.

## Acceptance gates

1. Check the new theorem and raw type in Integration CI. Keep E1P-1 through E1P-4,
   their raw types, the E1S shared declaration, and the inherited source and revision
   checks. Bind the new theorem and replay in `specifications/KERNEL-UNIFY-U3-E1P-results.json`.
2. Build the original `e1PropagationReplay` and the separate `e1SharedPropagationReplay`
   from `benchmarks/E1SharedPropagationReplay.lean` on the same runner. Run the independent
   oracle. Compare every successor word to the original evaluator in the three-step
   archived case, the CFL boundary case and the 64-cell, 256-step case. Match the archived
   nine independent binary64 words, all exact rational prefix bounds in both replays, and
   the final long-trace bound of `1 / 1099511627776`. Include the zero-step prefix.
   Repeat the archived rejection controls for CFL, box, non-finite state, empty trace,
   inconsistent state and cell counts, the signed-zero word mismatch, and insufficient
   budget. Exercise a non-finite timestep through the same checker.
3. Record the frozen proposal revision, replacement source revision, exact dependency
   and toolchain digests, Mathlib revision and replay binding in
   `specifications/KERNEL-UNIFY-U3-E1P-bindings.json`. Store the commands, executable
   digests, compared words, exact budgets and control outcomes in
   `evidence/E1/u3-shared-propagation-native-replay.json`. Keep the original replay and oracle
   in CI. Require green Integration and Documentation CI and independent review at the
   exact replacement head before accepting the binding.
