# E1I-B proposal for dyadic interval trajectory certification

**Status: proposed for independent freeze review.** Implementation begins after the freeze.
This is the first part of Option B from the [E1M propagation analysis](E1M-limiter-proposal.md#propagation-options-for-e1i).
The claim is an arithmetic discrepancy bound relative to the exact-real discrete trajectory at the represented inputs.
The [draft result map](E1I-B-results.json) pins the sources and the
[independent Python oracle](../benchmarks/ReviewCases/e1i_burgers_oracle.py).

## Kernel and inputs

Pin develop `e15de8b9f8281032fd24206ff04305270f847b8e` and Lean v4.36.0. Cover the uniform periodic,
first-order Burgers `CFDLean.Exec.eulerStepArray` and `CFDLean.Exec.ssprk3StepArray`, including
`Scalar.rusanov` and `axpby`. The real instance of these same kernels defines the exact reference.
Reuse the E0 array refinements to identify it with the discrete scheme. Keep the machine operation
association, periodic seam and stage order, including for one or two cells.
[Kernel](../CFDLean/Exec/Kernel.lean) · [Real scalar instance](../CFDLean/Exec/RealScalar.lean) ·
[Refinement](../CFDLean/Exec/Refinement.lean)

The trace contains one binary64 initial array, one common width word `dx`, a declared step count, and
one pair of timestep word and observed successor array per step, in order. Fix the FE or SSPRK3 choice
for the trace. Decode using `E1.value`. Require finite words, equal nonempty state sizes, decoded
`dx > 0` and every decoded `dt ≥ 0`. Use the same decoded timestep for all stages of that step.
The initial array and represented physical parameters are exact singleton intervals, including subnormal
values. Both signed zero words decode to zero. Word binding still distinguishes their encodings.
The real Shu–Osher coefficients are exact `3/4, 1/4, 1/3, 2/3`. Enclose these exact rationals in the
interval instance, and verify the corresponding machine coefficient words using E1S's existing pins.
[Decoder](../CFDLean/Exec/E1/Binary64.lean) · [E1S coefficient and stage binding](../CFDLean/Exec/E1/SSPRK3Checker.lean)

Initialization, timestep selection, entropy-solution accuracy, PDE and discretization error, and driver
integration are outside scope. The executable target is a checker of a supplied trace. This proposal
excludes SSPRK2, MUSCL trajectories, WENO, Euler, explicit widths and 2D.

## Backend and limits

An interval has dyadic rational endpoints `lo ≤ hi`, interpreted as a closed real interval.
The caller selects an integer precision `16 ≤ p ≤ 256`, with reference precision 80. For each primitive,
form the real operation's rational endpoint candidates exactly and round the lower endpoint down and
the upper endpoint up to the grid `2^-p ℤ`, using integer floor and ceiling. Prove the two rounding
inequalities for all rational inputs, including negative values. Primitive outputs have denominator
dividing `2^p`. The exact singleton constructor for finite decoded binary64 values permits denominators
dividing `2^1074` before their first operation. Reject when the rounded magnitude of either endpoint
exceeds `2^1024`. Under these input and result bounds, each primitive has a fixed number of bounded-size
integer operands and temporaries. For example, a nonzero endpoint has magnitude at least `2^-1074`,
so any endpoint quotient has magnitude at most `2^2098` prior to rounding.

| Primitive | Unrounded enclosure |
| --- | --- |
| Addition, subtraction and negation | Add corresponding endpoints for a sum, subtract opposite endpoints for a difference, and reverse and negate the endpoints for negation. |
| Multiplication | Minimum and maximum of all four endpoint products. Repeated operands use the same inclusion rule. |
| Division | Minimum and maximum of all four endpoint quotients. Require `hi < 0` or `lo > 0` for the divisor and prove nonvanishing throughout that interval. |
| Absolute value | Lower endpoint zero when the input contains zero, otherwise the smaller endpoint magnitude. The upper endpoint is the larger magnitude. |
| Maximum and minimum | Pointwise extrema of the two lower and two upper endpoints, respectively. Minimum can use negation and maximum. |
| `maxmodSame` | Compose the existing `Scalar.maxmodSame` expression with the total hull operations, with pointwise inclusion in the same real expression. The composition proves inclusion even when the argument intervals span more than one sign sector. |
| Constants | Contain the exact rational, using floor and ceiling for a non-dyadic coefficient and exact singletons for represented binary64 inputs. |

Use tri-state `x ≤ y` (true when `x.hi ≤ y.lo`, false when `y.hi < x.lo`) and `x < y`
(true when `x.hi < y.lo`, false when `y.hi ≤ x.lo`). The strict positive sign test is `0 < x`
with exact singleton zero. The remaining cases are undecided. Prove that a determined result equals
the predicate on every pair of represented real values.

The interval carrier uses the total maximum hull for `Scalar.max` at each Rusanov speed evaluation.
Monotonicity in both arguments gives
`max(L.lo, R.lo) ≤ max(l, r) ≤ max(L.hi, R.hi)` for `l ∈ L` and `r ∈ R`, including overlapping
and identical intervals. Outward rounding preserves that inclusion. This lemma covers both faces of
each update and all three FE stages. Native word binding checks the machine execution independently.

Use a precision-indexed interval evaluation carrier with an absorbing error for failed primitives.
Instantiate the existing `Scalar` kernels using this carrier. Arithmetic propagates either failed operand,
even when the other operand is zero. Scan every result for failures. The pinned first-order kernel
consumes both fluxes, and SSPRK3 consumes the results of all three Euler stages and both blends. The
correspondence proof must account for each of those uses. A successful result implies that every
evaluated division feeding it was valid. The same maximum hull serves the comparison-free
`maxmodSame` composition.
E1I-M will need its own audit for the Boolean `ScalarSign.isPos` sites. This draft binds no MUSCL stencil.

Require `1 ≤ N ≤ 4096`, `1 ≤ K ≤ 256`, `N·K ≤ 262144`, and exactly `K` supplied step records.
Require independent nonnegative rational width and absolute-error budgets, each with reduced numerator
and denominator of at most 2,048 bits. Reject invalid precision, parameters, sizes and resource limits
before doing the corresponding kernel work. Validate each timestep and observed state before evaluating
its candidate step. A failure reports a reason, with the first affected prefix when applicable.
Among output-cell checks, check width before error. An output exactly at either limit is allowed.

## Trajectory checker and claims

The generic loop takes a step adapter that supplies a native transition and a successful interval
transition with a proof of refinement against the exact-real transition. The proof covers preservation of
shape and containment for any exact input inside the current enclosure and represented parameters.
Bind the executable Burgers entry point to the two pinned kernels and their refinements. The native
replay uses the observed predecessor and compares the entire recomputed successor by `Float.toBits`,
using the existing E1 injectivity result. No caller-supplied success Boolean is a proof of a model binding.

At prefix zero, let `V₀ = decode(U₀)` and `I₀[i] = [V₀[i], V₀[i]]`. At each later prefix `k`:

1. Recompute the pinned native successor from `Uₖ₋₁` and the represented parameters, and bind all observed words.
2. Evaluate the interval transition on `Iₖ₋₁` and the decoded parameters to obtain `Iₖ`.
3. Check each `hi − lo` against the absolute width limit and each
   `Bₖ[i] = max(|decode(Uₖ[i]) − lo|, |decode(Uₖ[i]) − hi|)` against the absolute error budget.
4. Carry `Iₖ` forward for the exact trajectory and `Uₖ` forward for the machine word binding.

The width budget applies at recorded prefixes. Every primitive checks the endpoint resource limit,
including intermediate stages. A rejected trace returns a reason and no certificate.
Acceptance returns the per-prefix maxima of the widths and of the cell bounds, starting at zero.
The proof identifies the enclosure and cell bounds at every prefix with those computed by the loop.
The loop can retain the current and next enclosures plus the prefix summaries. It need not store
all enclosures in the returned result.

| ID | Proposed obligation |
| --- | --- |
| E1I-B-1 | Prove outward rounding and inclusion for each primitive above, the exclusion-of-zero division precondition, and soundness of both determined results of each comparison. |
| E1I-B-2 | Prove the first-order interval FE and SSPRK3 instances refine the pinned real kernels pointwise upon success, using total maximum inclusion for the Rusanov speeds and propagating failed arithmetic. |
| E1I-B-3 | Prove successful checking binds the supplied trace to the pinned logical Float transitions and proves `Vₖ[i] ∈ Iₖ[i]` and `abs(decode(Uₖ[i]) − Vₖ[i]) ≤ Bₖ[i]` at every prefix and cell. Both reported maxima satisfy their requested limits. Specialize the generic theorem to the executable Burgers entry point. |
| E1I-B-4 | Run the exact, native, negative, comparison and empirical cost controls below. |

The proof does not need a CFL restriction or a contraction hypothesis. Native interpretation assumes
faithful compiled kernel and checker execution, agreement of native Float with Float.Model, faithful
word recovery, and faithful build provenance.

## Controls for freeze and implementation

- Replay the accepted E1P FE fixture `dx=3, A=2, U₀=[1,2,0], dt=[1/4,1/4,1/4]` and E1S SSPRK3
  fixture with the same width, radius and initial state and `dt=[1/4,1/8]`. Use `p=80`,
  width budget `2^-60`, and error budget `2^-50`. Check the independent binary64 successor words,
  exact rational iterate inclusion, and endpoint error bound at every prefix. Run the existing
  `checkPropagation` or `SSPRK3.checkTrace` on those same words with their published `2^-52` local
  budgets. Report the interval maximum cell bound and the weighted sum of its cell bounds alongside
  the returned E1P/E1S weighted L¹ bounds and their per-cell corollaries. Reuse the E1S stage words.
  Record this fixture comparison as empirical in the implementation acceptance record.
- With `p=80`, width budget `2^-60` and error budget `2^-50`, require acceptance of the near-sonic
  one-step FE case `U₀=[2^-81,0]`, `dx=1`, `dt=1/8`, where the two speed intervals overlap.
  With the same precision and budgets, require three accepted steps for both FE and SSPRK3 on
  the represented words of `U₀=[0.3,0.3,0.3,0.3,0.3,0.7]`, `dx=3`, `dt=1/4`. Check that the first
  FE update produces identical non-singleton enclosures at adjacent interior cells. Keep the singleton
  speed tie using `U₀=[-0.0]`, `dx=1`, `dt=0` with both budgets zero.
- With FE `U₀=[1/2,3/4,5/8]`, `dx=3`, three steps at `dt=1/8` and `p=64`, require
  acceptance with width and error budgets one. Tighten width to `2^-64` and require rejection at
  prefix two, after the first prefix reaches the cap. A zero error budget rejects at prefix one
  with width budget one. Also exercise a changed successor word, changed sign of an otherwise equal
  zero word, nonfinite parameter or observation, negative timestep, nonpositive width, invalid
  precision, oversized trace, invalid budget and shape mismatch. Exercise the backend divisor
  guard and endpoint limit directly, including error propagation through multiplication by zero.
- For both integrators and `p ∈ {64,80}`, measure grid and step pairs `(64,8), (512,16), (4096,8)`.
  Use the words produced by `dx = fl(1/N)`, `dt = fl(1/(8N))`,
  `U₀[i]=1/2 + ((17i mod 127)/256)`, width and error budgets `2^-40`.
  Record first and maximum width, maximum error bound, acceptance or first failure, and wall time
  of checking the already observed trace including native word binding. Identify the executable
  hash, checkout, toolchain and runner. These are empirical observations at the specified horizons.
  The operation count is linear in cells and steps with bounded precision and endpoint sizes.

Run `python3 benchmarks/ReviewCases/e1i_burgers_oracle.py` for the short controls, and add
`--measure` for the empirical Python feasibility matrix. After freeze, replay the pinned words
in a compiled control and regenerate evidence from Integration CI. Report Lean compilation,
hosted CI, comparator status, independent implementation review and scientific acceptance separately.
