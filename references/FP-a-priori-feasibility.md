# Feasibility study: a priori binary64 round-off theorems for cell-centered Burgers and Euler

**Status: study only (2026-11-30).** This document proposes no contract and changes no accepted scope. It answers
whether the repository can prove *a priori* round-off theorems for its cell-centered kernels. Such a theorem holds for
every admissible input without a runtime checker. It has the form: data in `[-A,A]`, a CFL condition with margin and
`n` steps imply that the Lean `Float` trajectory lies within an explicit `ε(n, N, A, λ, u)` of the exact-real
discrete trajectory. Here `λ = dt/dx` and `u = 2^-53`.

Every statement carries one of these labels:

- **[proven]**: an accepted theorem on `develop` or in an accepted PR, cited by declaration.
- **[inspected]**: read in a pinned source revision, cited by path and revision.
- **[built]**: a scratch build that we ran. The log is summarized in [Appendix A](#appendix-a-scratch-build-record).
- **[estimate]**: a derivation on paper or an empirical script. It is not a proof.
- **[opinion]**: a recommendation.

Inspected revisions: `develop` at `1035376b8328332c9c8f9d7922934cc2a45f2fec` (also the head of release PR #106),
E1S proposal PR #105 at `58b8d4afd78207787faa1662235fc4bf74b39e75`, Lean `v4.36.0`
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, as pinned by `lean-toolchain` and [E1](E1.md)), Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

No feasibility note, floating-point dependency or standard-model lemma existed on `develop` or in an open PR on
2026-11-30 **[inspected]** (`git grep` for `standard model`, `Flean`, `FloatSpec`, `a priori` and the open PR list
#104, #105, #106).

## Summary for the reviewer

1. **Foundation.** Use **FloatLib** (`lean-dojo/FloatLib` at `7835e85c`). It builds unmodified on our exact Lean
   and Mathlib pins **[built]**. It uses only `propext`, `Classical.choice` and `Quot.sound` **[built]**. It already
   proves that core `Float` `+ − × ÷ sqrt` equal its round-to-nearest-even model and gives the relative error lemma
   with an underflow term **[inspected, built]**. An in-repo proof of the same bridge is a multi-thousand-line job
   **[estimate]**. The cost of FloatLib is a large dependency (about 7 minutes cold build of the closure we need) and a
   toolchain coupling.
2. **Targets.** First-order Burgers with Forward Euler (1D) and SSPRK3 (1D), and a future first-order 2D Burgers kernel
   on MD-MESH, admit a useful a priori theorem with a bound linear in `n`. MUSCL and both Euler targets do not: they
   have no contraction, so the bound grows exponentially. Euler also lacks quantitative positivity.
3. **Plan.** FP-1 foundation (can start now), FP-2 a priori Burgers Forward Euler (consumes accepted E1P-2/E1P-3, can
   run in parallel with E1S), FP-3 a priori Burgers SSPRK3 (must wait for accepted E1S-2). See [Q5](#q5-recommendation).

## Q1 — Lean core `Float` semantics at the pinned toolchain

All paths are relative to `src/lean/Init/Data/` of Lean `v4.36.0` (`611c117b`) **[inspected]**.

**`Float` is defined through a logical model.** `Float/Float.lean:37-44` defines
`structure Float where ofModel :: toModel : Float.Model`. The operations `add`, `sub`, `mul`, `div`, `neg`
(`:76-110`), `sqrt` (`:478`), `fma` (`:486`), `abs` (`:532`), `le`/`lt` (`:116-123`), `ofBits`/`toBits`
(`:134`, `:147`) and `ofScientific` (`OfScientific.lean:35`) are `@[extern]` definitions **with a model body**. The
kernel reasons with the model body. Compiled code calls the C function. The transcendental functions (`sin`, `exp`,
`log`, `pow`, …, `:344-471`), `cbrt`, `ceil`/`floor`/`round`, `frExp`, `scaleB` and `toString` are opaque.

**Rounding is given as an algorithm, not as a specification.** `Float/Model/Unpacked/Round.lean:49-53` defines
`roundToNearestEven` as the **only** rounding mode, with no mode parameter and no status flags. `roundWithAccuracy`
(`:149`), `round` (`:178`) and `normalize` (`:189`) implement it with guard and sticky bits. There is no theorem in core
that the result is the nearest representable value.

- **Subnormals** are represented (`UnpackedFloat.finite s m e`, `Unpacked/Basic.lean:44-52`).
- **Overflow** goes to `±∞` after rounding with an unbounded exponent (`Pack/Basic.lean:53-54`), as IEEE 754 requires.
- **NaN.** `Float.Model` is a `UInt64` with a canonical NaN (`Float/Model/Float.lean:33-38`,
  `Format/Valid.lean:23-25`). `ofBits` canonicalizes NaN (`:233`).
- **Signed zero.** Opposite-signed zeros sum to `+0` (`Operations/Add.lean:21-37`).

**`max` and `min`.** Core `Min Float`/`Max Float` (`Float/Float.lean:595-599`) are IEEE 754-2019 `minimum`/`maximum`
(`Operations/MinMax.lean:24-73`): NaN propagates and `−0 < +0`. Kernel evaluation confirms
`min 0 (−0) = 0x8000…` and `max 1 NaN = NaN` **[built]**. The Burgers kernel does **not** use core `max`. Its
`Scalar Float` instance (`CFDLean/Exec/Kernel.lean`) defines `max a b := if a ≤ b then b else a`, so on finite
values it selects one operand exactly. The Euler drivers (`FVMain.lean:173`, `FV2Main.lean`) pass core `max`. On
finite values it also selects one operand. `abs` clears the sign bit and is exact.

**Kernel evaluation works.** `decide +kernel` proves `0.1 + 0.2 = ofBits 0x3FD3333333333334`, `1e308 + 1e308 = ∞`
and the bits of `sqrt 2` in seconds, with no `native_decide` **[built]**.

**What E1 already gives.** `E1.value` (`CFDLean/Exec/E1/Binary64.lean`) decodes a word through
`x.toModel.unpack` into `Option ℚ`. `value_isSome` **[proven]** says the decoder succeeds exactly on finite values.
E1 states **nothing about rounding**. It uses exact rational replay instead. So E1 gives the decoder, which is the
left-hand side of a standard-model lemma. It does not give the rounding property itself.

## Q2 — Candidate floating-point libraries

Every build used Lean `v4.36.0` and Mathlib `fc4f59e5` under
`LEAN_NUM_THREADS=2 systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 nice -n 19`. The scratch
project was never merged. See [Appendix A](#appendix-a-scratch-build-record).

| | FloatLib | FloatSpec | Flean (MinusGix) | flean (josephmckinsey) | Olver error arithmetic |
| --- | --- | --- | --- | --- | --- |
| Source | `lean-dojo/FloatLib` | `Beneficial-AI-Foundation/FloatSpec` | `MinusGix/flean` | `josephmckinsey/flean` | `Athena-Types/mechanized-precision` |
| Revision inspected | `7835e85c` (2026-11-27) | `158263e9` (2026-09-13) | `ab9fe01a` (2026-07-22) | `b5e0bde6` (2026-04-07) | `3f88b0eb` (2025-02-17) |
| Licence | MIT | Apache-2.0 | MIT or Apache-2.0 | Apache-2.0 | LGPL-3.0 |
| Activity | very active, CI green | active (5418 commits), CI green | 575 commits, no CI runs | 52 commits; README points to a rewrite | static |
| Own Lean / Mathlib | **`v4.36.0` / `fc4f59e5` (same as ours)**, `fixedToolchain := true` | `v4.34.0-rc2` / `85e3a25e` | `v4.27.0-rc1` / `32d24245` | `v4.27.0-rc1` / `2f24e66e` | **Rocq + Flocq, not Lean** |
| Size (`.lean`) | 473k lines, 2158 files (library 337k, 1672 modules) | 197k lines, 80 files | 99k lines, 264 files | 2.6k lines, 9 files | no Lean code |
| Builds on our pin | **yes, unmodified** [built] | **yes after a small patch** [built]: lint flags off, 2 proof repairs in `IEEE754/Bits.lean` | **no** [built]: 6 errors, then 7 deeper errors after 2 patch rounds | **no** [built]: 3 errors, downstream blocked | not applicable |
| Build time / peak memory | 7 min 10 s / 1.8 GB for the 463-module closure of the error lemmas | about 2 min / 4.7 GB after the patch | — | — | — |
| RNE definition | `roundAt … nearestEven` | Flocq `Znearest`, `Round_NE` | all 5 modes | partial | — |
| Relative error with underflow term | `one_add_mul_abs_roundAt_sub_le_add`: `(1+u)·|rnd x − x| ≤ u|x| + (1+u)η`; `mixedError_toReal_add` | `error_N_FLT`, `relative_error_N_FLT` | per mode | basic | relative only |
| Sterbenz | `ExecFloat.Binary.sub_of_sterbenz` (with finiteness) | `sterbenz` | `sterbenz_*` | no | no |
| `sqrt` error | `mixedError_toReal_sqrt` | `sqrt_error_N_FLX` | `fpSqrtFinite_correct` | no | no |
| Overflow | finiteness hypotheses, `isFinite_add_of_mixedError`, `abs_toReal_le_posMaxFinite_of_isFinite` | Flocq overflow | yes | partial | no |
| `#print axioms` | the three standard axioms on the 8 lemmas checked [built] | the three standard axioms on the 6 lemmas checked [built] | not verified | not verified | — |
| Computable | executable soft float; `float_decide` by `decide +kernel` | executable reference operations | stated by the project | yes | — |
| Bridge to core `Float` | **proved**: `ofFloat_{add,sub,mul,div}_of_isFinite`, `sqrt` (`Native/Sqrt.lean`), `le_iff_toReal_le_of_isFinite`, `ofFloat_ofNat` | **proved** to `Float.Model`: `model64OfBinarySingleNaNFloat_B{plus,minus,mult,div,sqrt}_RNE` | none | `native_decide` tests only | none |

Notes **[inspected]**:
- FloatLib documents its trust surface in `TRUST.md`. It runs `leanchecker`, `leanchecker-paranoid` and `con-ron` on
  its proofs by evaluation. It also trusts the compiled constructor-index tag read.
- FloatSpec puts names such as `sterbenz` and `error_N_FLT` in the root namespace. That risks clashes on import.
  It also needs `cslib`.
- For Flean and FloatSpec, `lake update` kept Mathlib but moved Mathlib's transitive dependencies. The manifests had to
  be repaired by hand. FloatLib caused no drift, because its manifest equals ours.
- The arXiv number given in the task for FloatLib (2609.19352) was not opened. The claims above come from the code.

**In-repo alternative.** Prove only the needed standard-model lemmas about `Float.Model`, using the E1 decoder. See Q3
for the cost. It has no dependency and no toolchain coupling. But it redoes the hardest part that FloatLib and FloatSpec
already prove: FloatLib has about 17.5k lines and FloatSpec about 20k lines that touch `Float.Model` or
`UnpackedFloat` **[inspected]**.

## Q3 — Cost of the bridge

**Needed operations.** `+ − × ÷` (all targets), `sqrt` (Euler only), `abs`, negation, `le` and the selection
`max` (all targets), and the decoding of the literal words `2`, `0.5`, `0.25`, `0.75`, `1/3`, `2/3`.

**With FloatLib** **[estimate, built evidence for the ingredients]**. The bridge lemmas exist. The remaining work is a
thin wrapper of about 150–300 lines:
1. `E1.value x = some (ofFloat x).toReal` for finite `x`. This connects the accepted E1 decoder to FloatLib.
2. Restate `|fl(a∘b) − a∘b| ≤ u·|a∘b| + η` for `Float` with `u = 2^-53`, `η = 2^-1075` and a finiteness hypothesis.
   Restate no-overflow as `|a∘b| ≤ (2 − 2^-52)·2^1023` ⇒ finite.
3. `abs`, negation and the `if a ≤ b then b else a` selection are exact. Use `le_iff_toReal_le_of_isFinite`.
4. The literal words, by `decide +kernel`.
The hardest item is the finiteness side condition. It must be threaded through every operation of the kernel.

**With FloatSpec** **[estimate]**. The same wrapper, plus maintaining a patch for `v4.36.0` and namespace hygiene.
About 300–500 lines plus a fork.

**In-repo** **[built sketch + estimate]**. The scratch file `AddRNE.lean` states `add_isRNE`. For finite `x`, `y` and
`x + y`, the decoded sum is the round-to-nearest-even of the exact sum. The decoder is the same as `E1.value`. It
checks in about 7 s. What is proved: the reduction of `add_isRNE` to three lemmas, covering all zero and finite cases,
sign algebra and exponent alignment, plus the shift lemma `(em >>> n).mantissa = m / 2^n`. What is left as `sorry`:
- (A) `unpack ∘ pack` preserves the value of a finite rounded output;
- (B) `roundWithAccuracy` is round to nearest even. This is the **hardest lemma**. It needs the guard/sticky invariant
  across repeated `shiftRightOne`, the `Nat.log2`/`targetExponent` arithmetic, the carry renormalization and subnormal
  clamping;
- (D) decoded words lie on the binary64 grid.
The sketch also found a pitfall, checked by the kernel: (A) is **false** for an arbitrary `UnpackedFloat`.
`pack (.finite + 1 0)` decodes to `2^-1074`. The lemma must carry the canonical-form invariant. Estimate: 3,000–6,000
lines for `+ − × ÷` and more for `sqrt`, compared with the 17–20k lines the libraries spend.

**Remaining trust assumptions (any route)**:
1. The compiled C code and the hardware implement the model: SSE2 binary64 (not x87), round to nearest, no flush to
   zero, no `-ffast-math`, no FMA contraction across Lean operations, a correctly rounded `sqrt`. The C bodies in
   `lean.h:3373-3377` are plain operators **[inspected]**. This is the same native execution assumption as E1.
2. Lean's kernel and the three standard axioms. With FloatLib, also its compiled constructor-tag trust (`TRUST.md`).
3. Proofs by `native_decide` or `#eval` evidence are not trusted. Kernel `decide` avoids them.
4. Transcendental functions stay opaque. The targets use none in the kernel; the `fv1d` initial condition uses `sin`
   only in the driver.

## Q4 — Feasibility per target kernel

### Common skeleton

Write `H` for the exact-real step and `Ĥ` for the binary64 step decoded to reals. An a priori theorem has three parts.

1. **Local bound.** For machine inputs in a box `[-B,B]^N` that satisfy the CFL condition, every cell satisfies
   `|Ĥ(U)_i − H(U)_i| ≤ δ(B, λ)`. The proof uses the standard model `|fl(z) − z| ≤ u|z| + η` on each operation
   (`η = 2^-1075` for `×` and `÷`, `η = 0` for `+` and `−`) and a finiteness (no-overflow) side condition.
2. **Domain retention.** The machine state stays in a slightly larger box: `B_{k+1} = B_k + δ(B_k)`. The exact step
   keeps `[-B_k,B_k]` (B1 `step_bounds` / `eulerStep_mem` **[proven]**). The CFL condition is imposed on the final box
   `B_n`.
3. **Propagation.** A stability property of the *exact* map converts local bounds into a trajectory bound.

### 4.1 Burgers, first-order Rusanov, Forward Euler, uniform periodic — **feasible (linear bound)**

**Operation inventory** **[inspected]** (`CFDLean/Exec/Kernel.lean`, `rusanov`, `eulerStepArray`, `Scalar Float`):
per face `uL*uL`, `/2`, `uR*uR`, `/2`, `+`, `/2`, `abs` ×2, `max` (`if a ≤ b then b else a`), `/2`, `uR−uL`, `×`,
`−`. Per cell: `F_R − F_L`, negation, `/dx`, `dt*`, `u[i] +`. There is no `sqrt`, no subtraction of nearly equal
large data beyond the jump `uR−uL`, and no division by data. Every divisor is `2` or `dx`.

**Local bound shape** **[estimate]**. A running-error analysis that follows this operation order gives
`δ_FE(B,λ) = u·B·(c₀ + c₁·λB) + O(u²) + O(η/dx)`. With exact powers of two for `/2`, the
[script](../benchmarks/fp_apriori_estimate.py) obtains `δ_FE = 2.25u, 3.5u, 6u, 7.25u` at `B = 1` and
`λB = 0.05, 0.1, 0.2, 0.25`. That is `c₀ ≈ 1`, `c₁ ≈ 25`. The dependence on `dx` enters only through `λ` and the
underflow term `η/dx`. The underflow term is negligible unless `dx < 2^-900`.

**No overflow** **[estimate]**. All intermediate magnitudes are bounded by `B²` and `λB²`. A hypothesis
`B ≤ 2^500` and `dx ≥ 2^-500` excludes overflow with a very wide margin. The no-overflow lemma is short once
the standard model carries the finiteness hypothesis.

**Domain retention** **[estimate]**. `B_n ≤ A·(1 + c·u)^n ≈ A(1 + c·u·n)`. At `λA = 0.2`, `B_n/A − 1` is about
`7·10^-13` after `10^3` steps and `7·10^-7` after `10^9` steps. The CFL hypothesis must be `4B_n·dt ≤ dx`, so the
theorem needs a margin. Example: `4A·dt ≤ (1 − θ)·dx` with `θ ≥ c·u·n`. The script shows that the exact endpoint
`λA = 1/4` fails on `B_n`. A margin of `10^-6` covers about `10^9` steps.

**Propagation** **[proven ingredients]**. E1P-3 `propagation_bound` (`CFDLean/Exec/E1/Propagation.lean`) already has
the exact a priori shape. It takes a trajectory `U` that stays in a box, a CFL condition `4A·dt ≤ dx` and a local
budget per step. It returns `dx·‖U_k − H^k(U_0)‖₁ ≤ N·dx·Σ_{j<k} budget_j`. The a priori theorem instantiates
`U` with the decoded `Float` trajectory, the box with `B_n` and the budget with the constant `δ_FE(B_n,λ)`. So
E1P-1 and E1P-2 are reused unchanged, and E1P-3 is reused as a lemma.

**Final bound** **[estimate]**: mean cell error `‖U_n − V_n‖₁/N ≤ n·δ_FE(B_n,λ)`. The per-cell corollary is
`|U_{n,i} − V_{n,i}| ≤ N·n·δ_FE`. The factor `N` is an artifact of passing from L¹ to L∞. A monotone Burgers scheme is
not L∞-nonexpansive in general, because the map does not commute with adding constants.

**Comparison with E1P a posteriori certificates** **[estimate, empirical]**. Output of
`python3 benchmarks/fp_apriori_estimate.py`. The initial data are `0.5 + sin(2πx)`, as in the `fv1d` driver.

| Run | Measured mean / max error | E1P a posteriori (tightest budgets), mean / cell | A priori, mean / cell |
| --- | --- | --- | --- |
| FE, `N=16`, `λA=0.2`, `n=50` | `4.7e-17` / `1.7e-16` | `4.5e-15` / `7.3e-14` | `4.9e-14` / `7.9e-13` |
| FE, `N=64`, `λA=0.2`, `n=100` | `1.5e-16` / `1.0e-15` | `1.2e-14` / `7.5e-13` | `1.0e-13` / `6.4e-12` |
| FE, `N=64`, `λA=0.25`, `n=100` | `1.1e-16` / `1.1e-15` | `1.2e-14` / `7.4e-13` | not applicable: CFL fails on `B_n` |

The a priori bound is about 4 to 10 times looser than the tightest E1P certificate. Both are about 100 to 1000 times
above the measured error, because both add worst-case rounding linearly. This pessimism is acceptable. The a priori
result needs no trace, no checker run and no run-specific evidence.

### 4.2 Burgers SSPRK3 (the default `fv1d` path) — **feasible (linear bound), after E1S-2**

**Operation inventory** **[inspected]**: three `eulerStepArray` calls and two `axpby` calls
(`fun p q => a*p + b*q`) with `threeQuarters = 0.75`, `quarter = 0.25`, `third = 1/3` and `twoThirds = 2/3`.
`3/4` and `1/4` are exact words. `1/3` and `2/3` round to `3fd5555555555555` and `3fe5555555555555`, with errors
`−1/(3·2^54)` and `−1/(3·2^53)` (as recorded by the E1S proposal at PR #105 head `58b8d4a`).

**Local bound** **[estimate]**. Reuse the E1S local combination with a priori budgets instead of checked ones:
`b = (2/3)·((e₁+e₂)/4 + r₂ + e₃) + r₃ + B·2^-54`. Here `e_j = δ_FE(B_stage,λ)`. The term `r₂ ≤ u·(0.75B + B)` comes
from rounding `0.75·x` (a product by `3/4` is not exact in general) and from the sum. `0.25·y` is exact unless the
result is subnormal. The term `r₃ ≤ u·(B/3 + 2B/3 + B)`. The script gives `b ≈ 6u…11u` at `B = 1` for
`λB = 0.05…0.25`.

**Stage-domain retention** **[estimate]**. The exact SSPRK3 stages are convex combinations of Forward Euler outputs.
B2 `ssprk3Step_iterate_stable` **[proven]** keeps them in the box. The machine stages satisfy
`Y₁ ∈ B+δ`, `Y₂ ∈ B+2δ`, `Z ∈ B+2δ+r₂`, `Y₃ ∈ B+3δ+r₂`. So one step enlarges the box by at most a few `δ`. The CFL
condition is imposed on `B_n` plus one stage enlargement.

**Propagation** **[proven ingredients / pending]**. The convex-combination argument is the E1S-2 claim: exact SSPRK3
is order preserving and sum preserving on the box, so E1P-1 gives L¹ contraction. That claim is **proposed, not yet
frozen** (PR #105). An a priori SSPRK3 theorem must consume the accepted E1S-2. It must not reprove it. The a priori
work adds only the a priori `e_j`, `r_j` and the stage box.

**Bound and comparison** **[estimate, empirical]**:

| Run | Measured mean / max | E1S-style a posteriori (measured per-operation budgets), mean / cell | A priori, mean / cell |
| --- | --- | --- | --- |
| SSPRK3, `N=16`, `λA=0.2`, `n=20` | `6.4e-16` / `1.5e-15` | `7.3e-15` / `1.2e-13` | `3.2e-14` / `5.2e-13` |
| SSPRK3, `N=64`, `λA=0.2`, `n=30` | `1.2e-15` / `2.7e-15` | `1.4e-14` / `9.1e-13` | `4.9e-14` / `3.1e-12` |

Note: the default `fv1d` CFL `0.4` gives `λA ≈ 0.4`. That is outside the sufficient condition `λA ≤ 1/4` of E1P/E1S.
The a priori theorem inherits this restriction. It would not cover the default run.

### 4.3 Burgers MUSCL + limiter (E0c) — **not useful beyond tens of steps (exponential bound)**

**Operation inventory** **[inspected]** (`CFDLean/Exec/MusclKernel.lean`, `LimiterKernel.lean`): the first-order
operations plus the slope differences, the limiter (minmod / generic `φ`) with comparisons, and the half-slope
corrections at each face.

**Domain retention** **[proven ingredients]**. `musclEulerStep_mem` and `musclSsprk3Step_iterate_stable`
(`CFDLean/Schemes/Burgers/RusanovMuscl.lean`) keep the exact iterate in `[m,M]` under `6·dt·max(|m|,|M|) ≤ dx`.
Machine-box growth works as in 4.1.

**Propagation** **[estimate]**. A limited MUSCL step is TVD and bounded, but it is not monotone. So it is not an L¹
contraction. The only general tool is a Lipschitz bound. `lipschitzOnBounds` and `eval_lipschitz_*` **[proven]** give a
face-flux Lipschitz constant on the box. A minmod reconstruction is 2-Lipschitz in sup norm. That gives a growth factor
`ρ ≈ 1 + 16·λA` per step. At `λA = 0.05`, `0.1`, `1/6`, the bound reaches `10^-6` after about 35, 22 and 16 steps.

**Verdict** **[opinion]**. Use the a posteriori E1 route for MUSCL (one checked step plus a checked trajectory). Do not
prove an a priori MUSCL theorem.

### 4.4 FV1D Euler, first-order Rusanov — **feasible only with an exponential bound and new positivity proofs; not useful now**

**Operation inventory** **[inspected]** (`CFDLean/Exec/FV1D.lean`, `euler`, `pressure`, `face`, `stepArray`):
pressure `(γ−1)·(E − m·m/(2ρ))` (`×`, `÷` by data, `−`), velocity `m/ρ`, flux products, endpoint speed
`|m/ρ| + sqrt(γ·p/ρ)`, `max`, face average and dissipation, `dt/dx`, update. There are divisions by the state
(`ρ`) and a `sqrt`. The pressure is a cancellation `E − m²/(2ρ)`, so its relative error grows like `E/p`.

**What FVP gives** **[proven]**. `step_admissible` (`CFDLean/Schemes/Euler/FV1DPositivity.lean`) gives strict
positivity of density and pressure after one step under a state-dependent CFL condition. It gives **no quantitative
lower bound**. The proof structure does give one for density. The other weights are nonnegative, so the density
update is at least the centre term. If the CFL condition has margin, `s(a+b)/2 ≤ θ < 1`, the centre weight is
`1 − s(a+b)/2 ≥ 1 − θ`, so `ρ_n ≥ (1−θ)^n·min ρ₀` **[estimate]**. A pressure (internal energy) lower bound needs a quantitative form of the
split-state lemma. It needs a lower bound on the internal energy of each Rusanov intermediate state. That bound is not
in the repository.

**Lipschitz constants** **[estimate]**. On `{ρ ≥ ρ_min, p ≥ p_min, |v| ≤ V}` the flux is Lipschitz with a constant of
order `1 + V² + (E/ρ_min)`. The speed has `∂c/∂p ~ 1/(ρc)`, which blows up like `1/sqrt(ρ_min·p_min)` near vacuum. A
system has no L¹ contraction. So propagation is `e_{k+1} ≤ (1 + λL)·e_k + δ`, which is exponential in `n·λL`.

**Domain retention** **[estimate]**. The machine state must remain admissible with margin. A computed speed that is too
small by `O(u)` (rounded `sqrt`) can break the CFL inequality. Hence the CFL condition needs a relative margin. The
computed pressure can become negative near vacuum. A priori retention needs the quantitative lower bounds above.

**Realistic horizon** **[estimate]**. With `λL ≈ 1` the bound doubles every step or so. A useful bound (`≤ 10^-6`)
lasts some tens of steps. That is useless for typical runs of thousands of steps.

**Verdict** **[opinion]**: not useful as an a priori target now. Euler binary64 certificates should be a posteriori
(E1-style local replay plus a checked trajectory with admissibility checked on the trace).

### 4.5 2D Burgers, first-order Rusanov on the refinable periodic mesh — **feasible (linear bound) once the kernel exists**

**Status** **[inspected]**. The kernel does not exist. `fv2d --model scalar` is linear advection with `upwind`
(`CFDLean/Exec/FixedMesh.lean`, `FV2Main.lean`).

**Planned kernel.** Flux `f(u) = ½u²·(1,1)`. On a face with area vector `S = (S_x, S_y)`, set `σ = S_x + S_y`. Then
`F(uL,uR;S) = ¼(uL² + uR²)·σ − ½·max(|uL|,|uR|)·|σ|·(uR − uL)`. It plugs into the accepted `transfers`/`scatter`/
`advance` traversal (FGA). Forward Euler is `advance`. SSPRK3 reuses `axpby` per cell.

**Order preservation** **[estimate]**. In each argument on `[-A,A]`, the 2D Rusanov flux has the same structure as the
1D flux scaled by `σ`. B1 monotonicity (`eval_mono_left`, `eval_anti_right`) transfers by scaling with `σ` and a
swap of arguments if `σ < 0` (`F(uL,uR;S) = −|σ|·eval(uR,uL)`). The Lipschitz constant in each argument is at
most `2A·|σ|` (`eval_lipschitz_left/right` **[proven]**, scaled by `|σ|`). The update `u_i − (dt/V_i)·Σ_f ±F_f` is monotone in `u_i` if
`dt·Σ_{f∋i} 2A·|σ_f| ≤ V_i` and monotone in each neighbour by flux monotonicity. For MD-MESH
(`CFDLean/Exec/PeriodicMesh2D.lean` `generate`): `q = 1/N`, `V = q²`, `S₀ = (q, −s·q)`, `S₁ = (0, q)`. Each cell has
two faces of each family. The condition is `4A·dt·(|1−s| + 1) ≤ q`. The Cartesian case `s = 0` gives `8A·dt ≤ q`.

**Reuse of E1P-1** **[inspected]**. `l1_contraction` is stated for an unweighted sum and a constant box
`Icc (fun _ => lo) (fun _ => hi)`. For MD-MESH every volume equals `q²`, so sum preservation of `Σ V_i u_i` is sum
preservation of `Σ u_i`. E1P-1 applies **unchanged**. A general fixed mesh with unequal volumes needs either a
weighted copy (`Σ V_i |·|`) or conjugation `w_i = V_i u_i`. Conjugation changes the box to per-cell bounds. Both are
small (about 50 lines), because the proof does not use the weights.

**Volume-weighted L¹.** The natural statement is `Σ_i V_i·|U_i − V*_i| ≤ n·(Σ_i V_i)·δ₂D`. It matches the E1P
`dx·‖·‖₁` form with `dx → q²`.

**Geometry in binary64** **[inspected + estimate]**. `generate` computes `q = 1/N`, `q*q`, `s*q` and
`i*q + s*(j*q)` in `α`.
- `q`, `q²` and the area vectors are exact if `N` is a power of two and `s·q` is exact. A dyadic `s` with few bits
  (for example `s = 1/2`) suffices. Centres and midpoints are exact for the same meshes, but they do not enter a
  first-order step.
- Otherwise the geometry rounds. All faces of one family share one rounded vector, and cell closure uses each family
  twice with opposite signs. So the closure identity `Σ_f S_f = 0` holds exactly for the rounded geometry. The rounded
  geometry is a valid translation-invariant mesh. The clean statement compares the machine run with the **exact
  scheme on the decoded geometry**. The geometry error is then a separate, discretization-like perturbation. It does
  not enter the round-off budget or the conservation identity of the reference.
- The machine `scatter` adds and subtracts the **same** face word for owner and neighbour. The rounding of the residual
  sums (`r[i] + fs[j]`, up to 4 terms per cell) enters the local budget `δ₂D`. It does not need machine conservation.

**Local bound** **[estimate]**. `δ₂D ≈ u·B·(c₀ + c₁'·dt·Σ|σ|·B/V)`. It has the same order as 1D, with a few extra
`u` from the 4-term accumulation and the `σ` products.

**A priori versus E1-style a posteriori in 2D** **[opinion]**. Both need the same new exact-real fact: monotonicity and
L¹ contraction of the 2D Forward Euler map under the CFL condition above. The a posteriori route adds a 2D replay
checker and a soundness proof, reusing the E1 decoder and exact rational replay. The a priori route adds the 2D
running-error analysis on top of the standard-model foundation. If the foundation of PR FP-1 exists, the a priori 2D
theorem is cheaper to *maintain* (no checker, no trace evidence). As the **first** 2D binary64 certificate, the
E1-style a posteriori extension is cheaper: it needs no floating-point foundation and the 1D E1/E1P infrastructure
transfers directly.

**Recommendation** **[opinion]**. Yes. Propose a small Path 1 milestone (working name **MD-BURGERS**) after MD-MESH
acceptance (done) and in parallel with LR-A1. Scope: an arithmetic-polymorphic first-order Rusanov flux for
`f(u) = ½u²(1,1)` on `Area α`; Forward Euler and SSPRK3 through the accepted FGA traversal; the real refinement; a
maximum principle and the 2D CFL above; monotonicity and L¹ contraction on the uniform-volume periodic mesh (E1P-1
reuse); a `fv2d --model burgers` executable path; and controls on Cartesian and sheared meshes. This milestone is the
prerequisite for both binary64 routes in 2D.

### 4.6 fv2d Euler, first-order Rusanov on the fixed mesh — **not useful (as 4.4), plus geometry rounding**

**Operation inventory** **[inspected]** (`CFDLean/Exec/Euler2D.lean`): the 1D inventory, plus `normalMomentum` (two
products and a sum with area components), `physical` (products with `a.1`, `a.2`) and face length
`sqrt(a.1² + a.2²)` multiplying the sound speed.

**Geometry** **[inspected + estimate]**. The area vector enters the conservative flux. The face length enters only the
dissipation speed. On Cartesian faces with exact `q`, `sqrt(q²) = q` exactly (correctly rounded `sqrt` of an exact
square). On sheared faces the length rounds, so the dissipation speed can be too small by a relative `O(u)`. This
needs a CFL margin. It does not need any conservation identity. As in 4.5, the owner and neighbour use the same face
word, and the reference should use the decoded geometry. So geometry rounding does not enter the conservation
identities of the reference scheme.

**Verdict** **[opinion]**: as 4.4. Exponential bound, missing quantitative positivity and no contraction. Use an
a posteriori route.

### Verdict table

| Target | Verdict | Main reason |
| --- | --- | --- |
| 1. Burgers FE, 1D periodic | **feasible, linear bound** | E1P-1..3 reused unchanged; local bound ~`6u·A` |
| 2. Burgers SSPRK3, 1D periodic | **feasible, linear bound** | needs accepted E1S-2; adds `A·2^-54` constant term |
| 3. Burgers MUSCL + limiter | **not useful** | no contraction; bound useless after ~20–35 steps |
| 4. FV1D Euler | **not useful now** | no contraction, no quantitative positivity, `sqrt` and `1/ρ` near vacuum |
| 5. 2D Burgers on MD-MESH | **feasible, linear bound, after a kernel milestone** | E1P-1 reused on uniform volumes; exact dyadic geometry |
| 6. fv2d Euler | **not useful now** | as 4, plus rounded face lengths need a CFL margin |

## Q5 — Recommendation

### Foundation **[opinion]**

Use **FloatLib** at `7835e85cafd3cc9af7ebfe194fa36c51f5e7a97c`. Reasons:
- It is the only candidate that builds unmodified on our exact pins.
- It already proves the bridge from core `Float` to round to nearest even, and the error lemmas we need.
- Its axiom profile matches ours. Its `decide +kernel` style matches the [performance guide](../docs/LEAN_PERFORMANCE.md).

FloatSpec is the fallback. It needs a patch and namespace care. The in-repo route is not worth its cost. Flean (both
forks) and the Olver mechanization are not usable on our pin.

### Proposed stacked milestones

Each PR needs its own frozen contract under the [amendment and milestone workflow](../CONTRIBUTING.md). The text below
is a proposal for those contracts.

**FP-1 — binary64 standard model (foundation).**
- *Scope.* Add FloatLib as a dependency of a new opt-in Lean library target (for example `FPApriori`), so the default
  `CFDLean` build and the paranoid comparator are not affected until the target is accepted. Add the wrapper of Q3:
  `E1.value` agrees with FloatLib's real value; the standard model for `Float` `+ − × ÷` (and `sqrt` for later
  use) with `u = 2^-53`, `η = 2^-1075`; no-overflow implies finite; exactness of `abs`, negation and the `Scalar Float`
  `max`; decoded values of the kernel literal words.
- *Formal obligations.* FP-1a decoder agreement. FP-1b standard model per operation. FP-1c finiteness. FP-1d exact
  operations and literals.
- *Executable obligations.* None.
- *Controls.* `decide +kernel` controls on the E1 native fixture words (`3feaaaaaaaaaaaab`, …), a subnormal case, an
  overflow case and a NaN rejection. `#print axioms` limited to the three standard axioms.
- *Out of scope.* Any kernel-level bound. `fma`. Transcendental functions.
- *Success.* CI builds the opt-in target within the CI time budget. The axiom audit passes. The lemmas are stated over
  `E1.value`.
- *Depends on.* E1-1 `value_isSome` only. **Can start now, in parallel with E1S.**

**FP-2 — a priori round-off for first-order Burgers Forward Euler.**
- *Scope.* For `eulerStepArray` on `Float`: an explicit rational `δ_FE(B, λ)` and the theorem
  `|Ĥ(U)_i − H(U)_i| ≤ δ_FE` for finite `U ∈ [-B,B]^N` and `4B·dt ≤ dx`; no overflow under explicit size bounds;
  machine-box growth `B_{k+1} = B_k + δ_FE(B_k)`; the trajectory theorem
  `dx·‖U_n − H^n(U_0)‖₁ ≤ n·N·dx·δ_FE(B_n,λ)` under `4B_n·dt ≤ dx`, with the per-cell corollary.
- *Formal obligations.* FP-2a local bound. FP-2b finiteness and box retention. FP-2c trajectory bound.
- *Executable obligations.* None for the theorem. Optional: a compiled control that prints `δ_FE` and the bound for the
  E1P 64-cell, 256-step fixture next to the E1P certificate `2^-40`.
- *Controls.* The [empirical script](../benchmarks/fp_apriori_estimate.py) as an independent oracle. The a priori
  bound must dominate every measured error and must reject the exact CFL endpoint.
- *Out of scope.* SSPRK2/3, MUSCL, nonuniform grids, Euler, discretization error.
- *Success.* The theorem needs no checker and no trace.
- *Depends on.* FP-1, plus accepted **E1P-2** (`eulerStep_monotoneOn`, `eulerStep_l1_contraction`) and **E1P-3**
  (`propagation_bound`) used as lemmas, and B1 `eulerStep_mem`. **Can run in parallel with E1S.**

**FP-3 — a priori round-off for first-order Burgers SSPRK3.**
- *Scope.* The local SSPRK3 budget of 4.2 with a priori `e_j`, `r_j` and the constant term `A·2^-54`. Machine stage
  retention. The trajectory theorem through the accepted E1S contraction.
- *Formal obligations.* FP-3a affine-combination bounds and coefficient words. FP-3b stage retention. FP-3c trajectory
  bound.
- *Controls.* The same oracle on SSPRK3. A control that the default `fv1d` CFL `0.4` is outside the hypothesis.
- *Out of scope.* As FP-2.
- *Depends on.* FP-1, FP-2 (local Forward Euler bound) and accepted **E1S-2** (exact SSPRK3 order and sum
  preservation and contraction). It may also reuse the E1S-1 coefficient-word facts. **Must wait for E1S acceptance.**
  It must not duplicate E1S-2.

**Later (not in the first three).** FP-4: 2D Burgers a priori bound after the MD-BURGERS kernel milestone of 4.5. The
first 2D binary64 certificate should be the cheaper E1-style a posteriori extension.

### What can start now

| Work | Start now? | Waits for |
| --- | --- | --- |
| FP-1 | yes | — |
| FP-2 | yes, after FP-1 | E1P (accepted) |
| FP-3 | no | E1S-2 acceptance |
| MD-BURGERS (Path 1) | yes | MD-MESH (accepted) |

### Top risks, ranked **[opinion]**

1. **Toolchain drift.** FloatLib sets `fixedToolchain := true`. Every Lean or Mathlib bump in CFD_Lean then waits for
   a matching FloatLib revision. *Mitigation:* keep the a priori work in an opt-in target. Pin FloatLib by SHA.
   Keep FloatSpec as the fallback.
2. **Verification cost of the dependency.** Cold build of the needed closure is about 7 minutes and 1.8 GB. The
   paranoid comparator and the external kernels would have to replay about 460 FloatLib modules. *Mitigation:* cache
   the dependency in CI, and decide in the FP-1 contract whether FloatLib enters the paranoid replay or is trusted at a
   pinned revision.
3. **Proof cost.** Threading finiteness through every kernel operation and writing explicit rational constants is
   mechanical but long. Estimate: FP-1 300 lines, FP-2 800–1,500 lines, FP-3 500–1,000 lines.
4. **Bound pessimism.** The a priori bound is 4–10× the tightest E1P certificate and 100–1000× the measured error. The
   per-cell corollary has a factor `N`. This is acceptable for a guarantee, but it is not a sharp estimate.
5. **`decide`/kernel performance.** Small here. Kernel evaluation is needed only for literal words and controls.
   The study found no need for large `decide +kernel` checks.

## Appendix A — scratch-build record

Scratch project: a Lake package with `lean-toolchain` `leanprover/lean4:v4.36.0`, Mathlib pinned at `fc4f59e5` and each
candidate required by Git SHA. Mathlib came from `lake exe cache get`. Every build ran under
`LEAN_NUM_THREADS=2 systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 nice -n 19 /usr/bin/time -v`.
The project was never merged. The full logs were kept outside the repository. The repository keeps the Q3
[sketch](../benchmarks/fp-feasibility/AddRNE.lean.txt) and the two patches
([FloatSpec](../benchmarks/fp-feasibility/floatspec-patched.diff), [Flean](../benchmarks/fp-feasibility/flean-patched.diff)).

| Step | Command | Result |
| --- | --- | --- |
| FloatLib build | `lake build FloatLib.Floats.Formats.IEEE754.Native.AddSub FloatLib.Floats.Formats.BinaryInterchange.Configured.MixedError FloatLib.Floats.Formats.IEEE754.Native.Roundoff` | exit 0, 463 modules, 7:10 wall, 1.76 GB peak, 0 warnings |
| FloatLib axioms | `#print axioms` on 8 lemmas, including `one_add_mul_abs_roundAt_sub_le_add`, `mixedError_toReal_add`, `mixedError_toReal_sqrt`, `sub_of_sterbenz` | `propext`, `Classical.choice`, `Quot.sound` only |
| FloatSpec build | `lake build` of the error and bridge modules | first: 30 errors (`linter.concreteInstances` promoted by its `warningAsError`); after turning the lint off: 2 proof errors in `IEEE754/Bits.lean:1955,2010`; after the patch: exit 0, 1:55 wall, 4.7 GB peak |
| FloatSpec axioms | `#print axioms` on 6 lemmas | the three standard axioms |
| Flean (MinusGix) build | `lake build` | 6 errors in 3 root modules; 2 patch rounds; then 7 errors in `CommonConstants` (`List.attachWith` API, `grind`); stopped |
| flean (josephmckinsey) build | `lake build` | 3 errors in `IntRounding` (removed Mathlib lemma, `positivity`); stopped |
| Core semantics | `decide +kernel` on `0.1+0.2`, `1e308+1e308`, `sqrt 2`, `min 0 (−0)`, `max 1 NaN` | all checked by the kernel in seconds |
| Q3 sketch | elaborate `AddRNE.lean` | about 7 s; `add_isRNE` depends on `sorryAx` through the 4 lemmas left open |

Not verified: the native-toolchain health of Flean and FloatSpec (only their CI status was read), FloatLib modules
outside the built closure, and the FloatLib paper.
