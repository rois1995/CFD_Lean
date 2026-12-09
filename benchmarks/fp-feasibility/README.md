# Scratch records for the a priori binary64 feasibility study

These files support [references/FP-a-priori-feasibility.md](../../references/FP-a-priori-feasibility.md).
No Lake target, CI job, catalog entry or module graph uses them.

## Provenance and licences

| File | Origin | Licence | Copyright | Status |
| --- | --- | --- | --- | --- |
| `floatspec-patched.diff` | [FloatSpec](https://github.com/Beneficial-AI-Foundation/FloatSpec) at `158263e983ec3925e02b10f5b312498bf414e0f1` | Apache-2.0 | the FloatSpec authors; the LICENSE file names no holder (repository owner Beneficial-AI-Foundation) | modified upstream code, scratch-build patch, not used by any build |
| `flean-patched.diff` | [Flean](https://github.com/MinusGix/flean) at `ab9fe01a3df2111f870c8275a0c76e8ee338cf28` | MIT or Apache-2.0 | (c) 2024-2026 MinusGix | modified upstream code, scratch-build patch, not used by any build; the patched build still failed |
| `AddRNE.lean.txt` | written for this study | as the CFD_Lean repository | CFD_Lean contributors | names Lean core v4.36.0 `Float.Model` definitions (Apache-2.0, Lean FRO) without copying their bodies; contains `sorry` on purpose |
| `build-record/` | written for this study; logs of scratch builds | as the CFD_Lean repository | CFD_Lean contributors | the logs quote compiler messages that name upstream files and lines |

Each diff carries the same notice in its header, as Apache-2.0 section 4(b) asks for modified files.

## Build record

`build-record/` makes the **[built]** claims of the study checkable. It holds:

- `scratch-project/`: the scratch `lakefile.lean` (stored as `lakefile.lean.txt`), `lean-toolchain` and final `lake-manifest.json`. It also holds
  `manifest-baseline.json` (identical to the CFD_Lean manifest) and `manifest-after-floatlib.json` (the same, plus
  only `floatlib` at `7835e85c`). The final manifest also lists FloatSpec, cslib and flean, because one scratch project
  required all candidates in turn. FloatSpec was required from a local patched copy (`../floatspec-patched`).
- `checks/`: the Lean files run with `lake env lean`. They are stored as `.lean.txt` so that no Lake target or module
  graph sees them; rename to `.lean` to run them.
  - `FloatLibAxioms.lean.txt`: 8 `#print axioms` (relative error, mixed error, Sterbenz, bridge) and a kernel check.
  - `FP1Lemmas.lean.txt`: the lemma set FP-1 would use (13 `#print axioms`) and the binary64 constants
    `unitRoundoffAt = 2^-53`, `underflowErrorAt = 2^-1075`.
  - `FloatSpecAxioms.lean.txt`: 6 `#print axioms`.
  - `KernelControls.lean.txt`: `decide +kernel` controls on NaN, signed zero, `min`/`max` and `sqrt 2`, with the matching
    `#eval` outputs of compiled code.
- `logs/`: verbatim output of the four `checks/` files and of the sketch, and a `.summary.log` for each build. A
  summary keeps the command, the count and first lines of `error:` messages, and the `/usr/bin/time -v` exit status,
  wall time and peak memory. Scratch paths are replaced by `<scratch>`.
  The logs name the scratch copies of the committed files: `<scratch>/axioms/X.lean` is `checks/X.lean.txt` and
  `<scratch>/sketch/AddRNE.lean` is `../AddRNE.lean.txt`.

Every build ran with
`LEAN_NUM_THREADS=2 systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 nice -n 19 /usr/bin/time -v`.
Some summary command lines were recorded in a shortened form (for example `lake build Flean (josephmckinsey)`).

To reproduce, create a Lake package from `scratch-project/`, run `lake exe cache get`, build the modules named in a
summary and run `lake env lean` on a file in `checks/`.
