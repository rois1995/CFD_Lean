# U3 · E1 one-step kernel pin amendment proposal

**Decision requested.** Freeze the active shared-kernel binding for the accepted uniform Burgers
Forward Euler step. U3 follows the [kernel plan](KERNEL-UNIFY-proposal.md#u3-pin-amendments) and
the implementation accepted in [U2](../reviews/KERNEL-UNIFY/U2-Acceptance.md). This amendment
covers [E1-1 through E1-4](E1-results.json) at their original hypotheses. The E1 trajectory
experiment retains its separate checkpoint and controls. The U5 certificate engine and the
other U3 certificate amendments retain their own reviews.

## Principles compliance

- Apply [Principles §§1–2 and 11](../roadmap/PRINCIPLES.md#1-the-trusted-object-is-the-formal-statement-and-checked-proof)
  and [Sequencing §13](../roadmap/SEQUENCING.md#13-e1--machine-arithmetic). Relate the shared
  operation-ordered array step to the existing Float, rational and exact-real readouts by
  equality. Keep the existing decoder, statement types, bounds, inputs, and native execution
  assumption.
- Apply [Principles §§7, 10 and 17](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable)
  and [Sequencing §5](../roadmap/SEQUENCING.md#5-extensible-pde--physical-model-capability-architecture).
  Use the shared uniform Burgers model and first-order FV update. Compose the accepted E1
  checker soundness theorem with the step equality. The U3 change binds the live result to
  the shared kernel through that witness.
- Apply [Principles §§12, 14 and 18](../roadmap/PRINCIPLES.md#12-maintain-a-strong-reference-mode-even-if-faster-modes-are-added)
  and [Sequencing §14](../roadmap/SEQUENCING.md#14-run-provenance-output-and-deterministic-reference-mode).
  Preserve the archived native observation and record the revised executable, source and
  dependency digests, toolchain, commands and output words for the shared replay.

## Inherited revisions and pins

The [independent acceptance](../reviews/E1/Acceptance.md) identifies implementation revision
`2a9fd68045d61b387dee853a3077cc56662ff6ea`. The current verifier compares the active files
below with the accepted blobs. The amendment retains all of those checks.

| Accepted path | SHA-256 at the reviewed revision |
| --- | --- |
| `CFDLean/Exec/Kernel.lean` | `5a01cf45d28ff448ef4a9e823d5c9c6ebb23819ebea49045139b953b90b692ac` |
| `CFDLean/Exec/RealScalar.lean` | `1ffa874a796385474f160a5508233bf91d48a356d655477beacb78e9ca5ad17c` |
| `CFDLean/Exec/E1/Binary64.lean` | `5741ec6216b01a748df80820180e7e2b058bba02666457a0d8dba84f294d5cbf` |
| `CFDLean/Exec/E1/ExactStep.lean` | `6ed302bb09ef4d901bef77466ae82d53c8fd68cb931e4b2cb4a0c1d9ee673567` |
| `CFDLean/Exec/E1/Budget.lean` | `5b42798dca6ff14d3d31b9f9bf7d727825fe116081707c805eb9626063402691` |
| `benchmarks/E1NativeReplay.lean` | `5f149fb4c733eef115c58b51dc505eb582517320f13e29284ddaadfac0b80a67` |
| `evidence/E1/native-replay.json` | `6287c6dc79b84898a303607081f4bc579f67f6a2e10b3f586aaa28776b64e4e1` |
| `specifications/E1-results.json` | `1496d921ec134d0715a7bbf4f8296e96b3c1253b584002edaed2004521571948` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |

The [native archive](../evidence/E1/native-replay.json) uses source revision
`493d0c9d0bf2b79222c262ff1f2f9c5adb77bc23`, with the same inherited kernel, native control
and toolchain. The [E1T review](../reviews/E1/Trajectory_Review.md) identifies the reviewed
checkpoint `334df7021ac8c10513bb2e05bdcdfd5dc98c37a0` and the retained byte-preserving
restack `38d0ada405287247e54514fbb39406273f4db19f`. Preserve the experiment's proposal,
proof map, result map, Lean trajectory module and compiled replay at the restack's contents,
as well as its experimental status and three-step scope.

The replacement starts from `99c64a72f79af6a2c35ec68968962d2d7f8c4c64`.
The implementation ledger will identify the exact replacement revision and dependency digests.

| Shared dependency | SHA-256 at the U3 proposal base |
| --- | --- |
| `CFDLean/Exec/FV/SpatialCompatibility.lean` | `a57058cd9af50e77dbf8a800cdf65f6e15b7f7b615aa500216d11b81490982f6` |
| `CFDLean/Exec/FV/Periodic1D.lean` | `b8da5fa3c18a990bda46285c5eb2b29a82b3487873e2d5d02319b44a61f02678` |
| `CFDLean/Exec/FV/Kernel.lean` | `43e3677fb6272479c97b49b65ccf7420d2cb03a6517cfa33736257fee0c414e1` |
| `lake-manifest.json` | `15607fa372b965d83bd80517c694e8dddf7ea9841212572e828ca8814c9f0f06` |

## Replacement and acceptance gates

1. Bind the active E1 replay to `uniformBurgersFirstOrder` in the shared compatibility layer.
   Use `eulerStepArray_eqGeneric` on complete arrays and compose it with `cast_step` and
   `real_cell_bound`. The accepted `checkStep` decision certifies the shared Float array
   through this equality. Retain the accepted checker and theorem statements, including the
   finite decoder, positive width, nonnegative timestep and budget, and per-cell exact bound.
2. Keep the archived `e1NativeReplay` in CI. Compile the shared E1 replay alongside it using
   the same toolchain on the same runner. Compare the original `dx = 3`, `dt = 1`,
   `[1, 2, 0]` case cell by cell with both the historical evaluator and the independent words
   `3feaaaaaaaaaaaab`, `3ff1555555555556`, and `3ff1555555555555`. Exercise the singleton
   seam, signed zero, zero timestep and finite underflow. Check that the accepted budget
   accepts the same observed words, and rerun the too-small and zero budgets, non-finite
   inputs, invalid width/timestep/budget and overflow rejection controls.
3. Record the frozen proposal, active source and dependency digests, native build/run
   commands, executable digests and recovered words. Keep E1T's compiled replay in CI and
   retain the historic E1/E1T evidence. Integration CI and an independent implementation
   review are required at the exact replacement head before updating the active binding.
