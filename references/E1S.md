# E1S first-order Burgers SSPRK3 proof map

The [frozen proposal](../specifications/E1S-ssprk3-proposal.md) and
[scope review](../reviews/E1S/Contract_Freeze.md) define arithmetic discrepancy
relative to the exact-real discrete SSPRK3 trajectory. The
[result map](../specifications/E1S-results.json) binds the results accepted in the
[independent implementation review](../reviews/E1S/Acceptance.md).

| Obligation | Proof and control |
| --- | --- |
| E1S-1 | In [the SSPRK3 proof](../CFDLean/Exec/E1/SSPRK3.lean), `step_words` binds the five observed stages to the logical kernel. `local_bound` uses E1 for the three Euler stages and exact rational checks for both affine combinations. The final combination has a separate coefficient term `A·2^-54`. |
| E1S-2 | [Rusanov contraction](../CFDLean/Schemes/Burgers/RusanovContraction.lean) uses the existing Euler order and box properties for each stage, SSP convex retention and sum preservation, and E1P's order-and-sum contraction result. |
| E1S-3 | `propagation_bound` gives the weighted L¹ enclosure for each prefix as the timestep varies. The shared [E1P lemma `cell_error_le`](../CFDLean/Exec/E1/Propagation.lean) gives the per-cell corollary by dividing the prefix bound by the positive cell width. `checkTrace_sound` applies it to the returned bounds. |
| E1S-4 | [The checker](../CFDLean/Exec/E1/SSPRK3Checker.lean) validates every stage, coefficient, decoded CFL, box, and budget before returning exact rational prefix bounds. `checkTrace_sound` binds the returned bounds to the decoded trace. [The driver](../FVMain.lean) consumes the stage observations that it records. |

Run the independently computed two-timestep fixture and the compiled control.

```sh
python3 benchmarks/ReviewCases/e1s_ssprk3_oracle.py
lake build --wfail e1SSPRK3Replay
sha256sum .lake/build/bin/e1SSPRK3Replay
.lake/build/bin/e1SSPRK3Replay
```

The control pins 30 words and verifies the two nonzero prefix bounds `57/2^53` and
`57/2^52`. The native controls and structured-run regression exercise acceptance
and rejection. The box and nonfinite-input controls use honest stage words. The
state predicate checks the cell count in isolation. In a full trace, the wrong-size
stage also fails the word comparison because every kernel stage preserves size.
See the [run guide](../docs/guides/run-output.md#e1s-evidence-for-the-burgers-ssprk3-trajectory)
for a full solver replay. Applying the logical theorem to native execution assumes
faithful compiled kernel and checker execution, faithful binary64 word recovery,
and accurate claimed build provenance. Initialization, timestep selection, driver
logic, diagnostics and discretization error are outside the arithmetic enclosure.
