# FP-1 packaging spike

Scratch record for the [FP-1 proposal](../../../../specifications/FP1-binary64-standard-model-proposal.md). No Lake
target, CI job, catalog entry or module graph uses these files. Lean and Lake files are stored as `.txt`.

## Layout

The spike used a detached worktree of `develop` at `db5b5b1568c7c47a7098e2bf0de12815c8ec01ff` with a package `fp/`
inside it, as the proposal specifies. `package/` holds the files of that `fp/` directory:

- `lakefile.toml.txt`: package `cfdlean_fp`; requires `cfdlean` from `..` and FloatLib by full SHA `7835e85c`.
- `lean-toolchain`: equal to the root file (`leanprover/lean4:v4.36.0`).
- `lake-manifest.json`: `cfdlean` as a path dependency, FloatLib, and the root's Mathlib pin with its transitive pins.
  The root `lake-manifest.json`, `lakefile.toml` and `lean-toolchain` of the worktree stayed unchanged (`git status`
  showed only `fp/` as untracked).
- `CFDLeanFP/Spike.lean.txt`: one CFDLean module (`CFDLean.Exec.E1.Binary64`) and one FloatLib module
  (`…IEEE754.Native.AddSub`) in one environment, with `#check` of `E1.value`, `value_isSome`,
  `ofFloat_add_of_isFinite`, and `value 1.0 = some 1` by `decide +kernel`.
- `CFDLeanFP/Audit.lean.txt`: `#print axioms` of the 29 FloatLib declarations the proposal composes and of
  `value_isSome`, and the binary64 constants `2^-53`, `2^-1075`.
- `CFDLeanFP/Controls.lean.txt`: controls C1–C7 of the proposal, one `decide +kernel` each.
- `CFDLeanFP/Export.lean.txt`: imports `Audit` and `Controls`, for `leanexport`.

The `.lake/packages` entries for Mathlib and FloatLib were links to the scratch project of the feasibility study,
which already held Mathlib from its cache. With `generate_import_graph.py --check` and
`generate_capabilities.py --check` run in the worktree with `fp/` present, both passed.

## Logs

Every Lean command ran under
`LEAN_NUM_THREADS=2 systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 nice -n 19`, on an 8-core local
machine. Scratch paths are replaced by `<scratch>`.

| Log | Command | Exit | Wall time | Peak memory |
| --- | --- | --- | --- | --- |
| `60-fp1-spike-warm.summary.log` | `lake build CFDLeanFP` (Spike only, FloatLib built) | 0 | 10.4 s | 3.1 GB |
| `61-fp1-audit.log` | `lake build CFDLeanFP.Audit` (verbatim axiom output) | 0 | 10.6 s | 3.1 GB |
| `62-fp1-controls.summary.log` | `lake build CFDLeanFP.Controls` | 0 | 2.0 s (module 0.4 s) | 0.8 GB |
| `63-fp1-cold-floatlib.summary.log` | `lake build CFDLeanFP` after removing FloatLib's build directory; 453 FloatLib modules | 0 | 11 min 34 s | 1.8 GB |
| `64-fp1-export.log` | `lake env leanexport CFDLeanFP.Export -- <export-names.txt>` | 0 | 12.7 s | 3.1 GB |
| `65-fp1-con-ron.log` | `con-ron --jobs=2 fp1.ndjson` | 0 | 45.1 s | 0.45 GB |
| `65-fp1-con-leche.log` | `con-leche --jobs=2 fp1.ndjson` | 0 | 34.9 s | 0.24 GB |
| `65-fp1-nanoda_bin.log` | `nanoda_bin` with a hand-written configuration | abort | 14.0 s | 0.9 GB |

Peak memory is the largest resident set of one process (`/usr/bin/time`). `nanoda_bin` stopped with a Rust stack
overflow when run by hand, also with `RUST_MIN_STACK` raised; the comparator harness was not used for it. `lean4lean`
and `leanchecker-paranoid` were not run. The export names are in `logs/export-names.txt`; the export itself (149 MB) is
not committed.
