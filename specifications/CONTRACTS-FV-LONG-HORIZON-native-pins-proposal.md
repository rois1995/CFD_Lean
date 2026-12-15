# F6B · Native capture and continuation source-pin amendment

This amendment defines the allowed source transition from F6B's
composition component `8460f9e9f22ae7af871197fbf8a676c71c89f96e`
([#377](https://github.com/rois1995/CFD_Lean/pull/377)). It preserves
the historical pins in the
[MD64 native source amendment](CONTRACTS-FV-MULTIDIMENSIONAL-native-pins.md)
and the [frozen F6 contract](CONTRACTS-FV-LONG-HORIZON-proposal.md).
The scientific result IDs, case inputs, budgets, limits, qualification
scope and stable historical interfaces retain their reviewed definitions.
The amendment concerns the native plumbing and its audited source identity.

## Principles compliance

Apply [7, composable certificates](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable),
[10, time](../roadmap/PRINCIPLES.md#10-time-evolution-is-more-general-than-one-fixed-explicit-step),
[14, run provenance](../roadmap/PRINCIPLES.md#14-a-formally-meaningful-run-needs-provenance),
[17, shared capabilities](../roadmap/PRINCIPLES.md#17-new-equation-systems-enter-through-capabilities-not-solver-clones)
and [18, backend precision](../roadmap/PRINCIPLES.md#18-arithmetic-precision-belongs-to-the-execution-backend).
Use the same finite-volume actions and ordered tableau to run the
legacy and F6 paths. Store and check data at the driver/verification
boundary. No new flux, reconstruction, limiter, mesh algorithm or time
scheme is authorized. The machine format of the solver remains binary64.

## Exact predecessors and permitted edit sites

The predecessor SHA-256 values below are the byte identities in the
reviewed tree and on the F5 tagged source tree.

| Source | SHA-256 | Allowed F6 change |
| --- | --- | --- |
| `FV1DUnifiedDriver.lean` | `a6b974df577f156cfad022782702cc210933b7eb21bb5f6a8421d7907a2b79a6` | Share the existing scheduled advance selection, expose optional observations of the returned values of the same tableau evaluation, and expose an explicit fixed-step cursor with a proof of ordered continuation. Preserve the old public entry types, materialization, CFL arithmetic and callback results. |
| `FVMain.lean` | `cb602fcb1f19bb0db2ed767384097ae14b79ec3344603a12352764e86b66ac0b` | Route the opt-in F6 flags and versioned case section through the existing periodic case resolver, native execution paths and shared time driver. Include uniform 1D Burgers alongside Euler in this new path. |
| `FV2Main.lean` | `890a223502d55c066e978541ce97bad24c0e591bd0d6fdd4eaef3b7338dbfeaf` | Route the opt-in F6 flags through the existing square periodic Burgers/Euler dispatcher. Expose actual conservative slots and use the same prepared WENO path and scale/rate normalization. |
| `lakefile.toml` | `826810b74142df6be50f00032276a602289d54bb2fcfb27d84f2d26d1afca65b` | An exact appendix for the compiled F6 verifier and its test entry if needed. Retain all preceding target records in their current order. |

Only the above historical live pin transitions are requested. Put the new
metadata parser and checkpoint transport in new files. On opt-in, extract
the new versioned section and route the remaining case fields through the
old decoders. Preserve the original case bytes and digest for the binding.
Keep `CaseFile/Schema.lean`, `CaseFile/Planar.lean`, the shared spatial
arithmetic and `Multidimensional/NativeCapture.lean` as historical source
inputs. Use the existing tableau evaluator for actual values, rather
than rebuilding intermediate states from the final output. Report native
branch decisions from the same spatial selection, carrying or proving
the decision equivalence where an observation is obtained from the
actual stage input after evaluation.

## Verification obligations and projection

1. Show source and statement preservation at every affected native pin.
   Retain the old source SHA maps, archived blobs and result bindings
   byte-for-byte. A new overlay in the verifier may project a specific
   reviewed successor hash to its exact historical Git blob before
   running existing compatibility checks. The overlay matches total file
   hashes or an exact target appendix. It never projects arbitrary
   working bytes or a directory glob. Reject a modified covered byte,
   an extra historical target, a foreign source revision or an
   unauthorized projection target.
2. Keep the existing setup and historical projections for BLK-HO, FP2,
   FP3, HO64 and MD64. The exposed cursor stores completed index,
   native clock word, state and applicable diagnostic accumulator.
   With pre-existing Rusanov/SSPRK3 actions and the same fixed plan,
   prove that concatenating two continuations yields the same ordered
   results as running over their combined length. Do not select or plan
   a new dt when resuming.
3. Re-run the archived MD64 legacy crosswalk and the historical F6A
   baseline on the changed executables. Compare the normal (no F6
   request) path using exact native words, time words, branch tags,
   output schema, solver dispatch and refusal outcomes. Include the
   existing periodic cases, prepared WENO cases and unsupported scopes.
   Retained qualifications select the new executable only after its
   own required staged evidence.
4. For the F6 mode independently compare actual successive stage data
   to the original native trajectory under the same plan. Where the
   solver supports a prepared spatial path, preserve the normal speed,
   CFL decision, chosen reconstructed states and finite-volume result.
   Validate native and exact clocks, geometry and segment linkage.
   Execute the positive and negative installed matrix on the exact
   integrated candidate before independent implementation ACCEPT.
5. Freeze this scope before changes to the pinned implementations.
   During implementation record each exact successor SHA-256, its
   committing source revision, original SHA-256 and projection target.
   Verify the exact diff and ordered imports, reject the negative pin
   mutation, and submit that exact source transition for independent
   inspection with the full F6 candidate. Preserve the prior accepted
   candidates and their bytes regardless of the new transition.

A change to source paths outside this table, accepted mathematical
statements, policy or frozen numerical acceptance requires its own
scoped review. Neither this proposal nor a future source identity
record constitutes native acceptance or authorizes production signing
or distribution.
