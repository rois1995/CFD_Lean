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

## B3 diagnostics: the subtraction lemmas

Logs in `logs/b3/`, scripts in `package/b3/` (`*.sh.txt`, `locate.py.txt`), the route in
`package/CFDLeanFP/SubRoute.lean.txt`. Same machine and memory cap as above. `progress.txt` lists every run with its end
time. The exports of the three FloatLib `−` lemmas are `lake env leanexport CFDLeanFP.ReplaySolution -- <name>`
(`export-*.time`; the one for `ofFloat_sub_of_isFinite` is the export of log `70`).

**B3.1: the other kernels, each alone, on each `−` lemma.**

| Kernel | How run | `ofFloat_sub_of_isFinite` | `abs_toReal_sub_sub_le_unitRoundoffAt` | `isFinite_sub_of_abs_toReal_sub_le_posMaxFinite` |
| --- | --- | --- | --- | --- |
| `con-ron` | by hand, export path only, as the harness calls it | accepts, 34 s, 0.49 GB | accepts, 33 s, 0.49 GB | accepts, 38 s, 0.35 GB |
| `con-leche` | by hand, as above | accepts, 30 s, 0.24 GB | accepts, 25 s, 0.26 GB | accepts, 20 s, 0.21 GB |
| `nanoda` | by hand, with the harness's own configuration (`num_threads` 4) | stack overflow (abort) after 15 s, 0.89 GB | the same, 19 s, 0.88 GB | the same, 20 s, 0.83 GB |
| `nanoda` | harness, `external_kernels` with only `nanoda`, no `--paranoid` | stack overflow; harness: "rejected" | the same | the same |
| `lean4lean` | by hand, `--import`, as the harness calls it | "deterministic timeout" at `addComponents_same_equal` after 87 s, 0.21 GB | the same, 74 s | the same, 16 s |
| `lean4lean` | harness, `external_kernels` with only `lean4lean` | no verdict in 25 min; stopped by hand | "deterministic timeout"; harness: "rejected" | the same |
| Lean default | harness, after the kernel above | not finished in 28 min (first run) | not finished in the rest of 7 min | not finished in the rest of 7 min |

For reference, through the same harness set-up `nanoda` and `lean4lean` accept `ofFloat_add_of_isFinite` (61 s and 95 s
for the whole run). A harness run without `--paranoid` runs the named kernel and then Lean's default kernel; it does not
stop at a rejection. A "deterministic timeout" is `lean4lean`'s fuel limit; the harness counts any non-zero exit as a
rejection. `lean4lean-fuel.log`: with `lazyDelta` fuel raised to 10^8, `lean4lean` reached the 16 GB cap after 450 s;
raising `whnf` fuel changed nothing. The first two harness runs used `timeout` (1800 s, then 420 s); `timeout` did not
stop the sandboxed kernel, so the later runs use `systemd-run -p RuntimeMaxSec=420`.

**B3.2: the slow declaration.** `lean4lean` names it, and `locate.py` finds it in all three exports:
`_private.FloatLib.Floats.ExecFloat.Backends.Compiled.Word.Full.Subtraction.Proof.0.FloatLib.Floats.Formats.BinaryInterchange.Model.NativeBinary64.addComponents_same_equal`
(FloatLib `FloatLib/Floats/ExecFloat/Backends/Compiled/Word/Full/Subtraction/Proof.lean:503`), declaration 9,546 of
20,908 in the `ofFloat_sub_of_isFinite` export (`b33-routeset-closure.txt` lists the three positions). Probes on that
export, each with a 20-minute limit (`b32-*.log`):

| Export | `leanchecker-paranoid` | Lean default (`leanchecker`) |
| --- | --- | --- |
| prefix up to the declaration, without it (9,545 declarations) | accepts, 18 s, 0.12 GB | accepts, 16 s, 0.19 GB |
| the same prefix with the declaration | not finished in 20 min, 7.0 GB | not finished in 20 min, 8.9 GB |
| the full export with only this declaration replaced by an axiom of the same type (`axiomatized-line.txt`) | accepts, 32 s, 0.25 GB | accepts, 25 s, 0.30 GB |

So this one declaration accounts for the whole time. It is a 20-line theorem: two `rw` with FloatLib lemmas that turn
both operands into dyadic values and their sum into the zero dyadic, closed by `rfl`. The `rfl` must show that rounding
the zero dyadic (`Internal.roundDyadic`) equals `packExactDifference false 0 (UInt64.ofNat exponent)`, with `exponent` a
free variable, by definitional unfolding. It is not a `decide` and computes no large number. During the FloatLib build
the whole 871-line module, kernel check included, took 5.7 s (log `63`); only the replay from the export is slow, in
every kernel except the two `con-*` kernels. Why the replay unfolds so much more is not determined; the in-build check and the
export replay can differ in unfolding strategy (reducibility hints, cached definitional-equality results). `leanchecker-paranoid` has the kernel's `Nat` literal extensions (its
binary contains the `Nat.pow` limit message) but no GMP symbols; Lean's default checker, which shares the normal runtime,
is just as slow, so missing GMP is not the cause.
Upstream issue: [lean-dojo/FloatLib#4](https://github.com/lean-dojo/FloatLib/issues/4), filed on 2026-12-02.

**B3.3: routes for `−`.**

- (a) A smaller FloatLib lemma for `−`: none of the three composed `−` lemmas avoids the declaration (all three exports
  contain it), and FloatLib's model-level `−` lemmas reach it through its compiled-word subtraction proof. No further
  FloatLib lemma was searched, because (b) works.
- (b) `x − y = x + (−y)` on core `Float`: `SubRoute.lean.txt` proves `float_sub_eq_add_neg (x y : Float) : x - y = x + -y`
  for every input, from Lean core definitions and FloatLib's public packing lemmas. It builds in 1.3 s
  (`b33-subroute-build.log`), with axioms `propext`, `Classical.choice`, `Quot.sound` (`b33-subroute-axioms.log`). The
  paranoid comparator accepts it with all six kernels in 33 s (`b33-comparator-route.log`), and accepts it together with
  the `+` and negation lemmas that FP-1b(−) and FP-1c(−) then use, 20,978 declarations, in 184 s
  (`b33-comparator-routeset.log`). That export contains no declaration from FloatLib's `Word/Full/Subtraction` modules
  (`b33-routeset-closure.txt`).
