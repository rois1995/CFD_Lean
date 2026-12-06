# U3 · E1S SSPRK3 kernel pin amendment proposal

**Decision requested.** Freeze the shared spatial and temporal binding of the accepted
[E1S SSPRK3 certificate](E1S-results.json). This follows the
[U3 plan](KERNEL-UNIFY-proposal.md#u3-pin-amendments) and the accepted
[U3 E1P propagation binding](../reviews/KERNEL-UNIFY/U3-E1P-Acceptance.md). The scope
is periodic uniform first-order Burgers and the existing binary64 trace checker.
Each completed step uses its recorded timestep in all three Forward Euler
instructions. Consecutive steps may have different recorded timesteps.

## Principles compliance

- Apply [Principles §§1–2 and 11](../roadmap/PRINCIPLES.md#1-the-trusted-object-is-the-formal-statement-and-checked-proof)
  and [Sequencing §13](../roadmap/SEQUENCING.md#13-e1--machine-arithmetic). Relate each
  accepted stage to a slot of the shared tableau, and the certified exact-real
  reference to the shared array trajectory. Preserve the checker conditions,
  the coefficient term `A / 2^54`, and the weighted and per-cell bounds.
- Apply [Principles §§7, 10 and 17](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable)
  and [Sequencing §5](../roadmap/SEQUENCING.md#5-extensible-pde--physical-model-capability-architecture).
  Reuse the full-array Forward Euler equality used by E1P and the ordered Shu–Osher
  tableau. Keep `cell_error_le` under its existing E1P pin and E1S catalog reference.
- Apply [Principles §§12, 14 and 18](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added)
  and [Sequencing §14](../roadmap/SEQUENCING.md#14-run-provenance-output-and-deterministic-reference-mode).
  Reproduce the accepted native words and structured driver record. Retain the
  assumptions of faithful compiled execution and word recovery and accurate provenance.
  The bound covers arithmetic discrepancy from the exact discrete trajectory.
  Initialization, timestep selection, driver logic, diagnostics and discretization
  error stay outside the bound.

## Inherited revisions and pins

The [independent acceptance](../reviews/E1S/Acceptance.md) names the frozen proposal and
oracle `712c37dcf9f7299c0417cdd97303fa48121e6d2d` and reviewed implementation
`2eec6b56b7f67d9508db6efbe1e98996ef93a86d`. The current verifier compares the proposal and
oracle with the frozen blobs, checks the acceptance and controls, and checks the E1S
result IDs, declaration bindings and raw types. Keep those checks and the inherited
E1, E1P, U3-E1 and U3-E1P checks. Preserve the E1S result map and its E1P per-cell
reference. Keep the driver's case, observation, certificate, and evidence format.

The replacement starts from `9166d71ac0c1a67abbb763c18d8b2b54797390c4`.
In the new ledger, pin these dependencies at their proposal-base contents along with
the inherited shared kernel and toolchain dependencies.

| Path | SHA-256 at the proposal base |
| --- | --- |
| `CFDLean/Exec/E1/SSPRK3.lean` | `405c34b086e7ebe2b4a4f642afac339be1a6ff76869358306c523d96e7eca3c2` |
| `CFDLean/Exec/E1/SSPRK3Checker.lean` | `28a77b94a5510aee0b08d7e0dde8c7b33c13fc45a93c86b716883073d76fc804` |
| `CFDLean/Exec/FV/Tableau.lean` | `0c609a7f04c483bd3965ead4c4c1eae958312c4eabfa02f660ee93422cf2fca8` |
| `CFDLean/Schemes/Burgers/RusanovSSP.lean` | `4bf15ebf8fe5b06feda07a5e4a2adacdfac5636f4ecebaa08eac921009b67c53` |
| `FV1DDriverStages.lean` | `f176cb7193e1009009d716a73261148054979958ca4e16c525fac80188c284ae` |
| `FV1DUnifiedDriver.lean` | `27f6ea9ef6b07970154bc543c2df6996f4b1f50985ef6d8acbc1f6ebe5c17f1f` |
| `FVMain.lean` | `a0f45e32aed3ea13c029dba7f959e1777fea779ef47f6435f923eab414f2443b` |
| `RunOutput.lean` | `2079e6ca006437d1b4fd87c22babbb16755ac827c4c04c1626470e6e75e33d1a` |
| `benchmarks/E1SSPRK3Replay.lean` | `7b51ec2419aec89e8a65fb81850f4105d92625414d57ab4e3fbb3300f22a6915` |
| `benchmarks/ReviewCases/e1s_ssprk3_oracle.py` | `876ebcb5e342180ebb34bdd2b9977e31352c2d653d0a12a4943177bd0b750b3b` |
| `cases/burgers-sine-e1s.json` | `6384fbbb1e38de9f3fcb1966f08c320614c9b3f69bad43df3dbf4722bd56bbbe` |
| `scripts/test_run_output.py` | `ae9f12c0381127554c010af26095df816d82c7c49b6210d39b6b3fcd6048541b` |

## Active binding and statement

In `CFDLean/Exec/E1/SharedSSPRK3.lean`, use the existing tableau evaluator and
read slots 1 through 5 in order as `first`, `second`, `blend`, `third` and `output`.
Slot 0 is the recorded step input. The three Forward Euler calls capture the same
`dt`, and the two blends use `axpby` with the tableau's existing coefficient and
operand order. The unit-valued time argument leaves the autonomous step
unchanged. The exact-real trajectory starts at the decoded initial state and
uses the shared tableau with exact-real coefficients at each recorded timestep.

The definitions below are in namespace `CFDLean.Exec.E1.SSPRK3`, with
`CFDLean.Exec`, `CFDLean.Exec.FV1D.Compatibility` and `CFDLean.Time` open.

```lean
def observeShared (dx dt : Float) (old : Array Float) (budget : Budgets) : Step :=
  let tab := FV.ssprk3Tableau (0 : Float)
  let slots : Vector (Array Float) 6 := FV.runTableau.evaluate (M := Id) tab
    (T := Unit) (fun _ _ _ => ()) (fun _ _ _ => uniformBurgersFirstOrder dx dt)
    (fun _ => axpby) () () old tab.count (Nat.le_refl _)
  ⟨dt, slots[1], slots[2], slots[3], slots[4], slots[5], budget⟩

noncomputable def sharedExactTrajectory (dx : ℝ) (dt : ℕ → ℝ)
    (initial : Array ℝ) : ℕ → Array ℝ
  | 0 => initial
  | k+1 => runAutonomous (FV.ssprk3Tableau (@Zero.zero ℝ Scalar.toZero))
      (uniformBurgersFirstOrder dx (dt k)) axpby (sharedExactTrajectory dx dt initial k)
```

Derive `observeShared = observe` for each step from full-array
`eulerStepArray_eqGeneric` on Float. Relate the exact-real trajectory to
`exactTrajectory` by induction using the same array equality on ℝ,
`ssprk3StepArray_eqTableau` and `ssprk3StepArray_refines`. Transport
`checkTrace_sound` to the following statement, with a new result and raw-type pin.

```lean
theorem checkTrace_shared_sound {dx radius : Float} {initial : Array Float} {count : ℕ}
    {coefficients : Array UInt64} {steps : Array Step} {bounds : List ℚ}
    (accepted : checkTrace dx radius initial count coefficients steps = some bounds) :
    ∃ x A : ℚ, value dx = some x ∧ value radius = some A ∧
      0 < x ∧ 0 ≤ A ∧ 0 < count ∧ steps.size = count ∧ coefficients = coefficientWords ∧
      ∃ npos : NeZero initial.size,
        letI := npos
        ∃ (U : ℕ → Fin initial.size → ℝ) (T : ℕ → ℚ),
          (∀ k < steps.size, value steps[k]!.dt = some (T k) ∧
            (0 ≤ T k ∧ 4 * A * T k ≤ x) ∧
            stepOK dx x A initial.size (inputAt initial steps k) steps[k]! = true ∧
            steps[k]! = observeShared dx steps[k]!.dt (inputAt initial steps k) steps[k]!.budget) ∧
          ∀ k ≤ steps.size, ∃ (qs : Array ℚ) (b : ℚ) (V : Fin initial.size → ℝ),
            (inputAt initial steps k).mapM value = some qs ∧
            Represents (qs.map fun q : ℚ => (q : ℝ)) (U k) ∧
            Represents (sharedExactTrajectory (x : ℝ) (fun j => (T j : ℝ)) (Array.ofFn (U 0)) k) V ∧
            bounds[k]? = some b ∧
            (b : ℝ) = (initial.size : ℝ) * (x : ℝ) *
              ∑ j ∈ Finset.range k, (localBudget A steps[j]!.budget : ℝ) ∧
            V ∈ Box initial.size (A : ℝ) ∧
            (x : ℝ) * l1Distance (U k) V ≤ (b : ℝ) ∧
            ∀ i : Fin initial.size, |U k i - V i| ≤ (b : ℝ) / (x : ℝ)
```

## Acceptance gates

1. Check the new theorem and raw type in Integration CI. Preserve E1S-1 through
   E1S-4, the shared E1P per-cell result, and all inherited source and type pins.
   The prior umbrella and Lake files may receive the exact additive import and
   executable entries needed for this amendment. Check those additions against the
   prior reviewed blobs and pin the resulting entry points. Bind the new theorem and
   replay in `specifications/KERNEL-UNIFY-U3-E1S-results.json`.
2. Build the original `e1SSPRK3Replay` and the separate `e1SharedSSPRK3Replay` from
   `benchmarks/E1SharedSSPRK3Replay.lean` on the same runner. Compare all five stages
   on each step of the accepted two-timestep case to the legacy observer and the
   independent oracle. Match all 30 binary64 words, the four coefficient words, both
   timestep words and the exact prefix bounds `[0, 57 / 2^53, 57 / 2^52]`.
   Keep the nine archived rejection controls for CFL, box, non-finite input, wrong
   coefficient and stage words, step count, cell size, and zero Euler and affine
   budgets. Record the oracle's words and exact bounds in the same canonical form
   as the compiled results and check their equality in the verifier.
3. Rerun the existing structured `fv1d` certification test for
   `burgers-sine-e1s.json`. Replay the accepted record with its input, width, radius,
   coefficients, recorded timestep words and five budgets per step. Check that the
   shared tableau reproduces all five serialized stage arrays and the checker
   reproduces each weighted L¹ and per-cell prefix bound. Preserve the accepted
   input-word and complete-trace digest checks and the check against solver snapshots.
4. Record the frozen proposal, replacement source revision and exact dependency
   and toolchain digests in `specifications/KERNEL-UNIFY-U3-E1S-bindings.json`.
   Archive the commands, toolchain and executable digests, normalized words and
   exact bounds, structured replay evidence and rejection outcomes in
   `evidence/E1/u3-shared-ssprk3-native-replay.json`. Store exact bounds as reduced
   fractions, including prefix zero. Require green Integration and Documentation CI
   and independent review at the exact replacement head before accepting the binding.
