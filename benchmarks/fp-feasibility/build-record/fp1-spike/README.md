# FP-1 packaging spike

Scratch record for the [FP-1 proposal](../../../../specifications/FP1-binary64-standard-model-proposal.md). No Lake
target, CI job, catalog entry or module graph uses these files. Lean and Lake files are stored as `.txt`.

## Layout

The spike used a detached worktree of `develop` at `db5b5b1568c7c47a7098e2bf0de12815c8ec01ff` with a package `fp/`
inside it. `package/` holds the files of that `fp/` directory:

- `lakefile.toml.txt`: the final form. Package `cfdlean_fp`; requires `cfdlean` from `.lake/cfdlean-src` (the
  worktree's tracked files at `HEAD`, staged with `git archive HEAD | tar -x`) and FloatLib by full SHA `7835e85c`.
- `lakefile.path-dotdot.toml.txt`: the first form, with `cfdlean` from `..`. It builds, but `lake comparator` cannot
  see the parent directory from its sandbox (`66a-…`).
- `lean-toolchain`: equal to the root file (`leanprover/lean4:v4.36.0`).
- `lake-manifest.json`: `cfdlean` as a path dependency, FloatLib, and the root's Mathlib pin with its transitive pins.
  The root `lake-manifest.json`, `lakefile.toml` and `lean-toolchain` of the worktree stayed unchanged (`git status`
  showed only `fp/` as untracked).
- `CFDLeanFP/Spike.lean.txt`: one CFDLean module and one FloatLib module in one environment.
- `CFDLeanFP/Audit.lean.txt`: `#print axioms` of the 29 FloatLib declarations the proposal composes and of
  `value_isSome`, and the binary64 constants `2^-53`, `2^-1075`.
- `CFDLeanFP/Controls.lean.txt`: controls C1–C8, one `decide +kernel` each.
- `CFDLeanFP/Decode.lean.txt`: `value_eq_match`, the public restatement of `E1.value` that FP-1a uses.
- `CFDLeanFP/ReplayChallenge.lean.txt`, `ReplaySolution.lean.txt` and `*.comparator.json`: a stand-in comparator
  challenge. Each FloatLib declaration is restated by `type_of%` with `sorry` and proved by the declaration itself;
  the controls and `value_eq_match` likewise.
- `CFDLeanFP/Export.lean.txt`: imports `Audit` and `Controls`, for the hand-run `leanexport`.

The `.lake/packages` entries for Mathlib and FloatLib were first links to the scratch project of the feasibility study.
The comparator does not accept links (`66a-…`), so the real directories were moved into `fp/.lake/packages`. With
`generate_import_graph.py --check` and `generate_capabilities.py --check` run in the worktree with `fp/` present, both
passed.

## Logs

Every Lean command ran under
`LEAN_NUM_THREADS=2 systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 nice -n 19`, on a shared
8-core local machine. Scratch paths are replaced by `<scratch>`.

| Log | Command | Exit | Wall time | Peak memory |
| --- | --- | --- | --- | --- |
| `60-fp1-spike-warm.summary.log` | `lake build CFDLeanFP` (Spike only, FloatLib built) | 0 | 10.4 s | 3.1 GB |
| `61-fp1-audit.log` | `lake build CFDLeanFP.Audit` (verbatim axiom output) | 0 | 10.6 s | 3.1 GB |
| `62-fp1-controls.summary.log` | `lake build CFDLeanFP.Controls` (C1–C7) | 0 | 2.0 s (module 0.4 s) | 0.8 GB |
| `63-fp1-cold-floatlib.summary.log` | `lake build CFDLeanFP` after removing FloatLib's build directory; 453 FloatLib modules | 0 | 11 min 34 s | 1.8 GB |
| `64-fp1-export.log` | `lake env leanexport CFDLeanFP.Export -- <export-names.txt>` | 0 | 12.7 s | 3.1 GB |
| `65-fp1-con-ron.log` | `con-ron --jobs=2 fp1.ndjson` (by hand) | 0 | 45.1 s | 0.45 GB |
| `65-fp1-con-leche.log` | `con-leche --jobs=2 fp1.ndjson` (by hand) | 0 | 34.9 s | 0.24 GB |
| `65-fp1-nanoda_bin.log` | `nanoda_bin` with a hand-written configuration | abort (signal 6) | 14.0 s | 0.9 GB |
| `66a-fp1-comparator-path-dotdot.log` | `lake comparator --paranoid`, `cfdlean` from `..` | 1 | 0.5 s | — |
| `66-fp1-comparator-full.log` | `lake comparator --paranoid`, 29 FloatLib declarations and C1–C7 in one configuration | 143 (SIGTERM) | over 40 min, in `leanchecker-paranoid` | — |
| `67-fp1-comparator-controls.log` | the same, C1–C8 and `value_eq_match`: all six kernels accept | 0 | 30 s | — |
| `67-fp1-comparator-floatlib.log` | the same, 29 FloatLib declarations, timeout 900 s | 124 (timeout) | 15 min, in `leanchecker-paranoid` | — |
| `68-fp1-comparator-per-lemma.summary.log` | one run per FloatLib declaration, timeout 120 s | 23 accepted by all six; 6 timed out | 22–120 s each | — |
| `69/*.log` | the three near misses with timeout 600 s, and `ofFloat_sub_of_isFinite` with 2700 s, with per-kernel timestamps | 0, 0, 0; sub: timeout | 122–133 s; sub over 45 min | — |
| `70-fp1-sub-paranoid.log` | `leanchecker-paranoid --from-export` on the `ofFloat_sub_of_isFinite` export | timeout | over 600 s | — |
| `71-fp1-decode-c8.log` | `lake build CFDLeanFP.Controls CFDLeanFP.Decode` (C8 and `value_eq_match`) | 0 | 1.4 s | 0.8 GB |

Peak memory is the largest resident set of one process (`/usr/bin/time`). It is not given for comparator runs,
because the kernels run inside the `bwrap` sandbox and their memory is not reliably attributed. In the `nanoda_bin`
log, GNU time prints `exit 0` after the signal; the line is annotated. `nanoda_bin` by hand stopped with a Rust stack
overflow, also with `RUST_MIN_STACK` raised; through the comparator harness it accepted every set it reached. The export
names are in `logs/export-names.txt`; the exports themselves (149 MB, 2.3 million lines) are not committed.
