# E1 independent implementation acceptance

Reviewed implementation revision `2a9fd68045d61b387dee853a3077cc56662ff6ea` (merged develop).
The independent external reviewer approved E1-1 through E1-4 at PR #91 head
`9b9e76d3b69122704afe780ce625d364ccf02531`. The reviewer requested a metadata-only rebase onto
`00ed18172e9540e42a947e06a9c613c25e421fb8` to preserve the acceptance decisions from PR #95.
The frozen E1 implementation and replay pins are unchanged across that rebase.

The decision accepts the [frozen one-step scope](../../specifications/E1-burgers-step-proposal.md) and its four
[result bindings](../../specifications/E1-results.json). The [freeze](Scope_Freeze.md) remains in force.

| Obligation | Review finding |
| --- | --- |
| E1-1 | The pinned binary64 unpacker supplies the sign, integer mantissa and exponent. The decoder denotes each finite case by the signed mantissa times a rational power of two. Both zero encodings map to zero, subnormals retain their exact value, and infinities and NaNs return none. `value_isSome` checks that the classification agrees with Lean's finite predicate. The decoder controls exercise the least subnormal, least normal and largest finite values, a negative normal, signed zeros and both non-finite classes. |
| E1-2 | `cast_step` commutes with the full array update. The face proof preserves the Rusanov operations including absolute value and maximum. The update uses the same indexing and width/timestep association on both sides. The exact controls cover an oriented periodic seam and a singleton. The E0 refinement identifies the real array step with the mathematical step. |
| E1-3 | `checkStep` decodes all inputs, enforces a nonempty state, positive width, nonnegative timestep and nonnegative budget, and checks output size, presence, finite decoding and the exact rational inequality at every cell. `checkStep_sound` gives the real per-cell inequality and `real_cell_bound` identifies the real reference via `cast_step`. The controls exercise exact, rounded, underflow and rejected inputs, including an overflowing update at zero timestep. |
| E1-4 | The compiled control checks the three recovered words for the pinned kernel. The source, kernel and toolchain at the archived replay revision match the reviewed files. The archived evidence records the executable hash, toolchain, platform, command and exit status. This is an observed replay. Applying the logical result to native execution assumes faithful execution of the compiled kernel and faithful recovery of its binary64 output words. |

An independent replay using exact rational arithmetic and separately evaluated binary64 operations obtained
`[5/6, 13/12, 13/12]` and words `3feaaaaaaaaaaaab`, `3ff1555555555556`, `3ff1555555555555`.
The maximum absolute discrepancy is `1/6755399441055744`, attained at the middle cell. The
[proof map](../../references/E1.md) gives the Lean build and native replay commands. The
[archived native observation](../../evidence/E1/native-replay.json) retains its original source revision.

The accepted result concerns final cell values from one uniform first-order periodic Burgers Forward Euler step.
Its inputs are the values represented by the supplied words. Sampling, decimal parsing, timestep selection,
intermediate normality, SSPRK3 composition, trajectories and discretization error are outside this decision.
