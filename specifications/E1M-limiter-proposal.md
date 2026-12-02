# E1M proposal for one uniform Burgers MUSCL step in binary64

**Status: draft for independent scope review.** Lean implementation starts after an independent freeze.
The proposed certificate compares one observed step with the exact-real discrete E0c step at the represented inputs.
The [draft result map](E1M-results.json) binds the obligations and the [independent oracle](../benchmarks/ReviewCases/e1m_limiter_oracle.py)
supplies exact fixture values.

## Kernel pin and scope

The kernel snapshot is develop revision `afa398913c04022eb816566533ada8e40fc6c930`,
using Lean v4.36.0. The most recent edit of `LimiterKernel.lean` in that snapshot is
`1ce201a79c84c83853e3bc586df54e16103a7769`. The result map records hashes for the kernel sources and the E1 dependencies
`Binary64.lean`, `ExactStep.lean`, `Budget.lean` and `Propagation.lean`. At freeze, record those pins and the
reviewed revision and hashes of the proposal, result map and oracle. Verify the pinned sources against the snapshot.

The target is `CFDLean.Exec.limiterEulerStepArray` on a uniform periodic array with the six E0c slopes
`none` (unlimited central slope), `minmod`, `mc`, `superbee`, `vanLeer` and clipped `vanAlbada`.
The definition calls `limFacePlus` and `limFaceMinus`, which use `limSlopeAt` and `limiterSlope`.
It uses `prevIdx`, `nextIdx`, `Scalar.minmod`, `Scalar.min`, `Scalar.maxmodSame`,
`ScalarSign.isPos`, `Scalar.rusanov` and `Scalar.burgersFlux` from the pinned sources. Retain the native
association `u[i] + dt * (-(fluxRight - fluxLeft) / dx)` and the existing binary64 instances.
Reuse `limiterEulerStepArray_refines` to identify the real array reference with the accepted E0c scheme.
[Kernel](../CFDLean/Exec/LimiterKernel.lean) · [E0c refinement](../CFDLean/Exec/LimiterRefinement.lean) ·
[Burgers human sign-off](../reviews/Burgers-Implementation/Human_Signoff_2026-11-30.md)

The uniform Burgers `fv1d --limiter` path at this snapshot uses `limiterSsprk3StepArray`, whose Euler stages
call the target. If FV1D-U replaces the `--limiter` route before E1M acceptance, record that the certificate
applies only to the pinned E0c step. Driver integration, SSPRK composition, initialization, timestep selection,
graded meshes, WENO, Euler, 2D and
PDE or discretization error are outside this scope. [Current driver](../FVMain.lean) ·
[FV1D-U freeze](../reviews/FV1D-U/Contract_Freeze.md)

## Inputs, checker and theorem

Take `L : Limiter`, binary64 `dxWord`, `dtWord`, a nonempty binary64 input array `U`, an observed binary64
array `W` and an independently chosen rational per-cell absolute budget `b ≥ 0`. Use the accepted E1
decoder on parameters and every input and output word. Write `dx > 0`, `dt ≥ 0`, `u` and `w` for their
finite exact decoded values. Both signs of zero decode to zero. Require equal sizes and bind `W`
word for word to a recomputation of the pinned Float step. Thus an observed word mismatch rejects even
when two words decode to the same rational. The standalone comparison supplies the observation boundary for E1M.
[Decoder](../CFDLean/Exec/E1/Binary64.lean) · [E1 checker](../CFDLean/Exec/E1/Budget.lean)

Compute `r` by evaluating the pinned step on `u` in rationals. Accept exactly when the binding and domain
checks pass and every cell satisfies `abs(w[i] - r[i]) ≤ b`. Zero budget accepts exact output and rejects
any nonzero discrepancy. There is no CFL or additional limiter-domain check. The claim is a one-step arithmetic
comparison. The guarded denominators are nonzero in exact arithmetic and degenerate cases take the zero branch.
The checker rejects nonfinite inputs and final outputs. Its claim concerns final cell values.

Import the accepted E1 decoder and rational `Scalar` directly and reuse the E1P word injectivity lemma.
Keep the accepted E1 sources byte-identical to their verifier pins. In the new E1M modules, prove a public
rational Rusanov flux cast by unfolding the existing flux. Restate the private E1 pointwise comparison and its
soundness as public E1M declarations for the observation and rational reference. Put the rational sign instance,
limiter stencil cast and checker in those same E1M modules. [Rational execution](../CFDLean/Exec/E1/ExactStep.lean) ·
[Word binding](../CFDLean/Exec/E1/Propagation.lean)

The parameterized soundness theorem says that acceptance gives the finite decodings, domain and word binding above
and, for every cell `i` of the input, `abs((w[i] : ℝ) - H_L(uReal)[i]) ≤ (b : ℝ)`, where `H_L`
is the pinned exact-real step at the decoded parameters. To prove it, cast the rational stencil to reals and
transport the accepted rational inequality through the cast. Native interpretation assumes faithful compiled
execution of the kernel and checker, agreement of native Float with Float.Model (including word recovery),
and correspondence of the observed run with the pinned executable.

### Exact operation inventory

| Operation in the pinned stencil | Exact execution and correspondence |
| --- | --- |
| Periodic indices, differences `a = u[i] - u[prev]` and `b = u[next] - u[i]` | Same index functions and rational subtraction. Prove the casts at the reconstructed periodic stencil, including singleton, coincident neighbors and wrap. |
| Addition, subtraction, negation, multiplication, constants `0` and `2` | Existing rational arithmetic and cast identities. |
| `abs`, `max` | Existing rational `Scalar` and order-preserving cast. This includes the Rusanov speed. |
| `min`, `minmod`, `maxmodSame` | Same definitions using addition, negation and `max`. Add derived cast lemmas for the limiter compositions. |
| Division by two and the factor two in slopes, traces and flux | Exact rational evaluation and cast. These constants also have exact binary64 representations. |
| Strict `ScalarSign.isPos (a*b)` in van Leer and van Albada | New rational sign instance `decide (0 < x)`. Show its Boolean equality with the real instance after casting the rational product. |
| Van Leer `2*(a*b)/(a+b)` and clipped van Albada `(a*b)*(a+b)/(a*a+b*b)` | Existing rational division and cast with a new guarded expression case for each formula. When `a*b > 0`, both slopes have the same strict sign, so their sum and sum of squares are nonzero. When `a*b ≤ 0`, both exact backends return zero. |
| Burgers flux and Rusanov flux on the reconstructed traces, face difference, division by `dx`, multiply by `dt`, add center | Use the flux cast proved by unfolding and lift it through the reconstructed traces and step. The checker requires positive decoded `dx`. |

### Branch differences

The reference evaluates every limiter decision on its own exact intermediates. Recomputed Float values use their
own rounded intermediates. The independent replay compares predicate outcomes on the underflow control and checks
the kernel's corresponding compiled slope and output. In production the decision criterion is the final-cell
word binding and rational discrepancy. A branch difference with an over-budget effect rejects. A branch difference
with an in-budget effect is admissible. No branch flags are read from the observation or used to select the
reference branch. The proof uses the rational-to-real branch agreement and the observed-to-logical Float word
agreement separately. It therefore applies even when the Float and exact branch outcomes differ.

## Proposed obligations

| ID | Claim |
| --- | --- |
| E1M-1 | For every `L : Limiter`, rational `dx` and `dt`, and nonempty rational array `u`, casting the rational `limiterEulerStepArray L dx dt u` pointwise to ℝ gives the real evaluation on the cast parameters and cells. The new `ScalarSign ℚ` instance agrees with the real instance after casting. Together with `limiterEulerStepArray_refines`, this identifies the exact E0c step. |
| E1M-2 | Implement the fail-closed one-step checker above. Acceptance gives finite decoded parameters and cells, `dx > 0`, `dt ≥ 0`, a nonempty input, equal sizes, `b ≥ 0`, and a word-for-word binding of `W` to the recomputed Float step. For every cell `i`, the decoded observation satisfies `abs(w[i] − H_L(u)[i]) ≤ b` in ℝ. This holds even when Float and exact branches differ. |
| E1M-3 | Run the exact rational and native replay, acceptance and rejection cases, and smoke timings specified below for E1M. This is a control obligation with no theorem, as in E1-4. |

## Controls and implementation evidence

- For each limiter, use `dx = 3`, `dt = 1/16`, `[-2,-1,1,4,0,-3/2]` and budget `2^-49`.
  Check the six exact rational cells and the six native words pinned in the independent oracle. Require acceptance
  at that budget and rejection at zero. The six output patterns distinguish the limiter selections. A singleton
  `[1]` at the same parameters accepts at zero. For every limiter, also replay `[1,2]` at `dx = 1` and
  `dt = 1/16`, where each cell has `prev = next`. Pin exact cells `[9/8,15/8]` and output words
  `3ff2000000000000`, `3ffe000000000000` and require zero-budget acceptance. Exercise signed-zero decoding
  and rejection of the opposite observed zero word.
- For van Leer and van Albada, use `h = 2^-540`, state `[0,h,2h,0]`, `dx = h` and `dt = 1/16`.
  At cell 1, the Float product of equal positive differences is zero and the exact product is `h² > 0`.
  The Float slope is zero and the exact slope is `h`. The native output is the input word for word. The
  exact output divided by `h` is `[1/256,119/128,481/256,3/16]`. Both checkers must accept budget
  `(3/16)h` and reject half that budget. This directly exercises an underflow-induced strict sign flip.
- Exercise rejection of a NaN parameter, NaN input, infinite observed word, shortened observation, a same-sized
  finite incorrect observation, zero width, negative timestep, empty state and negative budget. A zero timestep
  with a finite signed zero input is covered by the signed-zero fixture. The oracle checks expected decisions
  independently of Lean.
- Run one 4,096-cell smoke check per limiter at `dx = 1/4096`, `dt = 1/32768` and
  `u[i] = ((17i mod 31)-15)/16`, budget `2^-49`. Record checker wall time with the executable SHA-256,
  toolchain, runner and revision. Time the check of an already observed result, including the word binding and
  rational comparison. Python oracle timing is a separate observation.

Run `python3 benchmarks/ReviewCases/e1m_limiter_oracle.py` during proposal review. After freeze, add a native Lean
replay in the E1 benchmark style and audit the new declarations and generated evidence. Report Lean compilation,
CI, any comparator run, independent implementation review and scientific acceptance as distinct states.
[Accepted native control](../benchmarks/E1NativeReplay.lean) · [Repository milestone workflow](../CONTRIBUTING.md#milestone-workflow)

## Propagation options for E1I

Options A, B and C and the recommendation are informative. Record their exclusion from the E1M freeze
in the freeze record. E1I requires its own proposal and independent freeze.

E1P/E1S use order preservation and sum preservation to contract the distance between two states. A TVD
bound controls the variation of one state. For example, with minmod, `dx=1`, `dt=1/64`,
`u=[1,2,4,7,0] ≤ v=[5/4,2,4,7,0]`, and the B3b minmod CFL holds at radius 7.
Increasing cell 0 reduces the right trace of cell 1 from `5/2` to `19/8`. Cell 2 has left trace 3
and unchanged right flux. With the Rusanov speed at that left face fixed at 3, the new value of cell 2
decreases from `3961/1024` to `63289/16384`. Conservation then makes the output L¹ distance
strictly greater than the input L¹ distance for this ordered pair. The unlimited central slope also falls
outside the E0c TVD hypotheses. [Contraction premise](../CFDLean/Time/L1Contraction.lean) ·
[B3b slope and CFL table](../references/Burgers-B3b.md)

### Option A. L∞ propagation from one-step budgets

Let `λ=dt/dx`. Compare two cell arrays in `[-A,A]^N` with uniform difference at most `e`. Each backward or
forward difference changes by at most `2e`. For the limited slopes, let `K` be a Lipschitz constant of the
two-difference slope in the max norm. Each face trace then changes by at most `T e=(1+K)e`.
E0c's slope constraints place the limited traces between adjacent cells, so take `R=A` for their magnitude.
For the unlimited slope, use cancellation `a+b=u[next]-u[prev]` in exact arithmetic. Its slope change is at
most `e`, its trace change at most `(3/2)e` and its trace magnitude at most `R=(3/2)A`.

| Limiter | Derivation of `K` on difference pairs | Trace factor `T` |
| --- | --- | --- |
| none | Mean of two differences has constant 1. Cancellation in the stencil gives the sharper trace factor. | 3/2 |
| minmod | On each same-sign sector the slope selects either argument, and on opposite-sign sectors it is zero. | 2 |
| MC | On a same-sign sector it selects `2a`, `2b` or the mean. The largest sum of absolute partials is 2. | 3 |
| superbee | The min/max selections on a same-sign sector choose among `a,b,2a,2b`, with largest gradient 1-norm 2. | 3 |
| van Leer | In the positive quadrant the derivative sum of `2ab/(a+b)` is `2(a²+b²)/(a+b)² ≤ 2`. Oddness covers the negative quadrant. | 3 |
| van Albada | With `D=a²+b²`, the derivative in `a` is `b²(-a²+2ab+b²)/D²` and the other is its swap. The sum of absolute values is at most `(a+b)²/D ≤ 2` on a same-sign quadrant. | 3 |

The limiter pieces agree across their selection boundaries. The rational pieces tend to zero on the clipping axes,
including the origin by homogeneity and boundedness on the unit circle. Integrate along a line segment across its
pieces to obtain the stated global constants for the slopes. The accepted B3-K flux bound gives `2R` per argument
on the trace box. Each flux changes by at most `4RTe`. Two fluxes per cell give a step factor
`G=1+8λRT`. With a checked E1M local budget `bₖ` and shared box at prefix `k`, the triangle inequality gives
`eₖ₊₁ ≤ G eₖ + bₖ`. For fixed `G>1`, `bₖ=b` and `e₀=0`, the bound is `b(Gᵏ−1)/(G−1)`.
For `G=1` use `kb`. A variable timestep gives the corresponding products of per-step factors.
[Accepted flux bound](../references/Burgers-B3.md#b3-k--lipschitz-certificate)

Check the decoded machine state in the shared box at every step. For each limited slope, the accepted E0c
CFL `λA ≤ 1/(4+2θ)` proves box retention for the exact trajectory from the initial box.
For `none`, require a separately justified exact-state bound, for example a checked enclosure.
A bound proved on a shared box is conditional on both trajectories belonging to the box at each comparison.

For `A=1`, `b=2^-49` and tolerance `10^-6`, the table gives the last prefix within tolerance.
The limited schemes satisfy the E0c CFL at both listed values of `λ`. On a unit periodic interval `dx=1/N`,
so the corresponding times are `kλ/N`.

| `λ` | Limiter | `G` | Steps | Time at `N=64` | Time at `N=1024` |
| --- | --- | ---: | ---: | ---: | ---: |
| 1/8 | none, conditional on box | 3.25 | 17 | 0.0332 | 0.00208 |
| 1/8 | minmod | 3 | 18 | 0.0352 | 0.00220 |
| 1/8 | MC, superbee, van Leer, van Albada | 4 | 15 | 0.0293 | 0.00183 |
| 1/32 | none, conditional on box | 1.5625 | 43 | 0.0210 | 0.00131 |
| 1/32 | minmod | 1.5 | 47 | 0.0229 | 0.00143 |
| 1/32 | MC, superbee, van Leer, van Albada | 1.75 | 35 | 0.0171 | 0.00107 |

The step count is independent of mesh size in this max-norm estimate. At fixed physical time and `λ`,
the number of steps grows with `N` and the bound grows exponentially in `N`. Actual stability may
exceed what these sufficient estimates certify.

### Option B. A posteriori trajectory enclosure with verified dyadic intervals

Start with intervals containing each exact decoded input. At each step propagate those intervals with the
same arithmetic-polymorphic E0c stencil and the recorded represented parameters. Check the observed
successor against the pinned machine step, and compare its decoded cells to *both* enclosure endpoints.
For an accepted cell interval `[l,h]` and machine value `w`, the arithmetic bound is
`max(abs(w-l), abs(w-h))`. The user supplies width and arithmetic error limits. Reject on invalid
parameters, an undecidable limiter branch, undefined interval division, excessive enclosure width or
error, or failure of the word binding.

Each operation needs an inclusion lemma for exact arguments contained in its inputs. Addition, negation
and subtraction use ordered endpoints. Multiplication and division use the extrema of the endpoint products
or quotients, with a proof that the divisor excludes zero. Constants and positive represented width must be
enclosed, with exact singleton parameters where available. Round each lower endpoint down and upper endpoint
up on the selected dyadic grid, and prove that rounding preserves inclusion. Use
`max([a,b],[c,d])=[max(a,c),max(b,d)]` and the endpointwise minimum hull, or derive the latter
through negation. An absolute-value hull has lower endpoint zero if the input contains zero, otherwise the
smaller endpoint magnitude, with the larger endpoint magnitude as upper endpoint. These total operations
need no decision about the ordering of overlapping intervals. Minmod and maxmod follow by composition.

A strictly positive branch requires the lower bound of the product to be positive. The clipped branch
requires its upper bound to be nonpositive, including the singleton-zero case. Where the product test
straddles zero with positive upper bound, reject even if the native branch is known. The existing
`ScalarSign.isPos` returns a Bool. Use the same Boolean kernel with a certified precheck of every guarded
slope predicate on the interval differences at the step input, or prove that a companion audit covers all
tested branches. Either way acceptance requires the audit to eliminate every undecided default. Propagate
invalid division as failure, including when a later operation could otherwise mask an invalid intermediate.
The interval inclusion proof and induction across prefixes carry the exact trajectory. The machine comparison
uses the resulting intervals and depends only on the separate word binding.

For width estimates, write `wₖ` for the maximum cell diameter and `R` for an envelope of both
trace intervals, which must be checked or justified by a sound intersection. Before endpoint rounding a
difference has width at most `2wₖ`. The direct minmod expression has width at most twice its maximum argument
width, and maxmod has the same width bound. This gives trace diameter at most `2wₖ` for none, `3wₖ` for
minmod, and `9wₖ` for MC and superbee. These are operation-wise bounds that count repeated occurrences. For the
flux, the centered term has diameter at most `RTwₖ` for trace widths at most `Twₖ`. The dissipative term has
diameter at most `2RTwₖ`, from the speed, trace difference and the product hull. Using the conservative
`4RTwₖ` per face gives `wₖ₊₁ ≤ (1+8λRT)wₖ + η`, where `η` bounds all endpoint-rounding
contributions through that step.

The quotient interval estimates depend on distance from a zero denominator. At a positive or negative
same-sign pair near `a=b=d` with difference intervals of width `D_w`, the natural quotient widths are
approximately `3D_w` for van Leer (numerator contributes 2, denominator 1) and `5D_w` for van Albada
(numerator contributes 3, denominator 2). For example the van Leer numerator width near `d` is
`4|d|D_w` and division by a sum near `2|d|` contributes `2D_w`. For van Albada the numerator
width is near `6d² D_w` divided by `2d²`. The denominator widths are near `2D_w` and
`4|d|D_w` respectively, multiplied through division by a slope near `d` divided by the denominator.
These estimates follow from the product and quotient hulls in the narrow-box limit. With slack, factors
`6` and `8` for the entire step at `λ=1/8` and `R=1` apply sufficiently close to these pairs.
A future checker can use actual width or certify the corresponding local hypotheses. Near zeros or highly
unequal differences, these estimates provide no horizon.

As a width-only projection, take `w₀=0`, `λ=1/8`, `R=1` for the limited schemes,
`R=3/2` for none, `η≤2^-70` per step and threshold `10^-6`. The geometric estimate gives
25 steps for none or minmod (factor 4), 16 for MC or superbee (factor 10), 20 for van Leer
(factor 6), and 17 for van Albada (factor 8). At `N=64` these are times about 0.031–0.049,
and at `N=1024` about 0.0020–0.0031. This assumes endpoint arithmetic precise enough to meet
the stated `η`, the appropriate trace and quotient conditions, and resolved branches at every step.
For example, if differences used in guarded branches are at least `10^-4` from zero in magnitude,
width `2wₖ ≤ 2·10^-6` leaves room to determine both signs before endpoint-rounding contributions.
A near-extremum or exact tie can make the guard undecidable from the first widened box. Machine-to-enclosure
distance can independently end acceptance sooner. No backend measurements or unconditional
acceptance horizon follow from these estimates.

For fixed precision and bounded exponent ranges, dyadic endpoint bit sizes remain controlled. The work is
`O(N)` interval operations per step and two arrays of intervals suffice for streaming. A rational step has
the same spatial count, but E1T's iterated exact rational denominators grow and can make arithmetic and
normalization dominate. Dyadic rounding trades that growth for increasing widths and occasional rejection.
Use exact E1T-style replay at short prefixes for overlap controls, and measure bit sizes, time, branch
rejections and width failures before extending the target horizon. [E1T review](../reviews/E1/Trajectory_Review.md)

### Option C. TVD and conservation as auxiliary bounds

For limited slopes under the E0c CFL, the exact trajectory remains in its initial cell range and has
`TV(vₖ) ≤ TV(v₀)`. The checker can measure `TV(uₖ)` and the decoded mean. For
`e=uₖ-vₖ`, the triangle inequality gives `TV(e) ≤ TV(uₖ)+TV(v₀)`. On a periodic grid there
are two paths between a minimum and a maximum, so `max(e)-min(e) ≤ TV(e)/2`. Hence
`‖e‖∞ ≤ |mean(uₖ)-mean(v₀)| + (TV(uₖ)+TV(v₀))/2`, by conservation of the exact mean.
The mean term can be measured and the bound remains finite over long runs. The TV term can already be
order one at common initial data and gives no small roundoff-scale enclosure by itself. Box and TV
constraints can tighten a verified interval enclosure when justified. Large-gradient data and the
unlimited slope limit this use of TVD.

### Recommendation and later Euler certificate

Recommend **Option B** for E1I, with a separate proposal and freeze. It gives local, checkable
enclosures without requiring a MUSCL contraction theorem, and a precision and width cost model that can be
measured. Use Option A as a short-horizon cross-check and E0c TVD as an optional invariant for the limited
schemes. A first E1I review should pin precision and resource limits, failure semantics, how the branch
audit covers the same stencil, short exact-replay controls, a near-extremum rejection, and measured
width and timing at representative grids. This proposal contains no multi-step implementation.

For later first-order Euler, the pinned Lean v4.36.0 `Float.sqrt` has a logical definition through
`Float.Model.sqrt`. The remaining work is a verified outward enclosure of the real square root,
checked `ρ>0` and `p>0` for both decoded machine states and every state in the exact enclosure used
by the flux, and suitable treatment of the system without the scalar L¹ contraction argument. An
interval certificate can use lower bounds for density and pressure, positive interval division, and
dyadic square-root endpoints verified by squaring. A finite machine state alone cannot establish
positivity throughout the exact enclosure. The later proof must account for the decoded gas
parameters, admissibility margins, and sound wave-speed bounds. E1I consumes no FP-1 results.
[Pinned Float source](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Float/Float.lean) ·
[A priori comparison](../references/FP-a-priori-feasibility.md)
