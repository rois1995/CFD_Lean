# E1W-B proposal — long-horizon Burgers arithmetic error

**Status frozen after independent review.** The proposal starts from `develop`
at `1be86f2990fa3a67151d2ad77ea1f92a7389c0c6` and uses per-step restart from
the E1W study. The stable dependencies are the accepted E1P propagation,
E1S stage and word checks, and E1I-B exact decoding and dyadic interval
operations. The [result map](E1W-B-results.json) binds the proposed
obligations and pins the inherited inputs.
[E1W study](../references/E1W-study.md) · [E1P](E1P-results.json) ·
[E1S](E1S-results.json) · [E1I-B](E1I-B-results.json) ·
[Freeze record](../reviews/E1W-B/Contract_Freeze.md)

**Owner decision, Andrea, 2026-12-04.** A contractive scalar scheme may use
a discrepancy-only certificate. E1W-B gates acceptance on the weighted
arithmetic error bound `dx·Σᵢ |qₖ[i]−wₖ[i]|`. Its budget applies to that
weighted norm. The per-cell output `rₖ/dx` can exceed the budget, especially on
fine grids. On the unit domain it is `N·rₖ`. Contracts that require a component
enclosure retain their width test.

The supported CFL is `A·dtₖ/dx ≤ 0.5`. Above 0.25 and through 0.5,
acceptance is data-dependent and requires the local guard at every FE
stage. CFL above 0.5 (`2A·dtₖ > dx`) is out of scope and fails with
`cfl-cap`. The two 1,000-step acceptance fixtures establish feasibility
for those traces.

## Inputs and exact trajectory

The scope is uniform periodic first-order Rusanov Burgers on a nonempty
one-dimensional grid, with Forward Euler or SSPRK3. One method applies
throughout the trace. Take the positive finite binary64 cell width `dx`,
the finite initial word array and a nonempty ordered trace of actual
binary64 timestep words and native stage words. Each `dtₖ` must be finite
and nonnegative. Every occurrence of a represented parameter in a real
formula denotes its exact decode.

Let `A = maxᵢ |w₀[i]|`, computed from the initial words. Check
`2A·dtₖ ≤ dx` for every timestep. B1/B2 then retain the exact trajectory in
`[-A,A]ᴺ`, including all its exact FE and SSPRK3 stages. The cap applies
throughout the trace, so the shared-box proof remains applicable after a
larger-CFL step if a later timestep meets its stronger guard.
[B1 bounds](../references/Burgers-B1.md) · [B2 SSP retention](../references/Burgers-B2.md)

For a fixed step `k` write `H` for the pinned exact-real FE map using
`dx,dtₖ`, and `S` for the exact SSPRK3 map built from this same `H`.
Take `q₀ = w₀` and `qₖ = Tₖ(qₖ₋₁)`, with `Tₖ = H` or `S` according to
the selected method. The decoded native final output is `wₖ`. The bound
covers arithmetic discrepancy from the exact discrete map. Initialization,
timestep choice, other fluxes and reconstructions, nonuniform or
nonperiodic grids, multidimensional cases and PDE discretization error
are outside scope.
[Array kernel](../CFDLean/Exec/Kernel.lean) · [Real refinement](../CFDLean/Exec/Refinement.lean)

## Local defect and prefix claim

Use `D(u,v) = dx·Σᵢ |u[i]−v[i]|`, equivalently the norm
`‖u−v‖₁,dx`. Evaluate `Tₖ(wₖ₋₁)` exactly in rationals. First-order
Burgers uses rational arithmetic, absolute value and maximum, so its
real interpretation agrees with this rational replay. Compute

```text
δₖ = D(Tₖ(wₖ₋₁), wₖ)
r₀ = 0
rₖ = Lₖ·rₖ₋₁ + δₖ
```

Successful contraction checks supply `Lₖ = 1`. The contraction is
required for the pair `qₖ₋₁,wₖ₋₁` along the exact paths they generate.
Thus the triangle inequality gives `D(qₖ,wₖ) ≤ rₖ` at each accepted
prefix, and every cell satisfies `|qₖ[i]−wₖ[i]| ≤ rₖ/dx`. Both values are
reported as exact rationals. The single numerical budget test is
`rₖ ≤ ε` for the supplied nonnegative rational `ε`. The E1E component
width limit `2^-48` plays no role in this acceptance predicate.

The FE step binds its one native output. SSPRK3 binds all five outputs
in the E1S order `Y₁,Y₂,Z,Y₃,W`. The native constants are the words
`3fe8000000000000`, `3fd0000000000000`, `3fd5555555555555`, and
`3fe5555555555555` for `3/4,1/4,fl(1/3),fl(2/3)`. The rational
reference uses exactly `3/4,1/4,1/3,2/3`. Replaying the native words checks
the actual operation order and coefficients. Comparing the complete
exact local output to the decoded native final word array includes the
rounding of the coefficients, both blends and all three FE evaluations
in `δₖ`. The direct defect computation uses the native restart input.
Intermediate radius estimates serve only to establish stage containment.
[E1S proof map](../references/E1S.md)

## Checked contraction up to CFL 0.5

When `4A·dtₖ ≤ dx`, use the accepted E1P/E1S contraction on the shared
box. The checker verifies membership of the decoded FE operands and
observed FE outputs in that box, including each such stage for SSPRK3.
The exact-trajectory induction and the accepted shared-box stage
retention put both exact paths in the box. A failed membership check
rejects this branch.

For `4A·dtₖ > dx`, the proposal requires a **new local FE contraction
theorem** of the following form. Fix any product of nonempty closed
intervals `B = Πᵢ Iᵢ`, `λ = dtₖ/dx ≥ 0`, and define

```text
α(a,b) = max(|a|,|b|)
F(a,b) = (a²+b²−2α(a,b)(b−a))/4
H(u)[i] = u[i] − λ(F(u[i],u[next i]) − F(u[prev i],u[i])).
```

For each interval compute bounds `mᵢ ≤ inf |Iᵢ|`, `Mᵢ ≥ sup |Iᵢ|`.
For a center `i` and either neighbor `j`, let `Jᵢⱼ` be an
interval enclosing `Iᵢ−Iⱼ`. Let `Sᵢ` contain `−1` when `Iᵢ`
intersects the nonpositive half-line and `+1` when it intersects the
nonnegative half-line. Set `Tᵢⱼ = 0` if `Mᵢ < mⱼ`. Otherwise set
`Tᵢⱼ = max({0} ∪ {s·z | s ∈ Sᵢ, z an endpoint of Jᵢⱼ})`.
Let `Uᵢⱼ = max(Mᵢ,Mⱼ) + Tᵢⱼ`. The checks use E1I-B outward
rounding at `p = 80` directly on the exact rational extrema of the
absolute-value and difference ranges. Reuse E1I-B's `round` and
`round_encloses`. The rectangle endpoints themselves can be nondyadic.
The guard comparisons are exact. A required range operation that fails
rejects the prefix.

**Theorem obligation.** If `λ(Uᵢ,prev i + Uᵢ,next i) ≤ 2` for every
cell, `H` is monotone on `B` and `D(H(u),H(v)) ≤ D(u,v)` for all
`u,v ∈ B`. The conclusion is a bound for the complete FE map on inputs
in the rectangle.

The neighbor comparisons use the accepted left-monotone and right-antitone
Rusanov flux results. Fix the two neighbors `a,c` and vary the center `b`
in its interval. The derivative of the outgoing minus incoming flux on a
smooth piece is

```text
[α(b,c)+α(a,b)+(b−c)∂ᵦα(b,c)+(b−a)∂ᵦα(a,b)]/2.
```

Partition the center interval at `0, ±|a|, ±|c|`. On each open piece the
speed derivative is zero on a neighbor branch or the sign of `b` on
the center branch. The checked bound covers both at possible ties.
The flux is continuous at the breakpoints, so the derivative inequality
gives the endpoint slope inequality across the pieces. The center
update is nondecreasing. In a one- or two-cell periodic stencil the
entries can alias. Prove coordinatewise monotonicity on the three
virtual slots first and then substitute the possibly repeated indices.
This accounts for both face contributions even when a neighbor repeats.

The finite-box order-and-sum argument from E1P extends to this product
box because pointwise minimum and maximum remain in `B`. Apply order
to their images and use periodic conservation to cancel the sum.
Multiplication by the common positive `dx` gives the weighted
statement. The existing Lean theorem uses common scalar endpoints, so
the product-box extension and the guard-to-monotonicity implication
are both new obligations.
[Flux monotonicity](../references/Burgers-B1.md) ·
[Accepted finite-box proof](../CFDLean/Time/L1Contraction.lean) ·
[Accepted shared-box contraction](../CFDLean/Schemes/Burgers/RusanovContraction.lean)

### Stage-local rectangles

Let `X = wₖ₋₁` and use unweighted radii for the local rectangles.
For a native stage vector `V` and radius `s`, take
`B(V,s) = Πᵢ [V[i]−s,V[i]+s]` with exact rational endpoints.
With `s₀ = rₖ₋₁/dx`, check the local FE theorem on `B(X,s₀)`.
This contains both inputs because the unweighted L¹ radius bounds every
component. In FE this suffices.

In SSPRK3, check the following three inputs with the same decoded
`dtₖ`. The stage defects here are unweighted L¹ distances.

| FE input | Radius and check |
| --- | --- |
| `X` | `s₀`, then `s₁ = s₀ + Σᵢ \|H(X)[i]−Y₁[i]\|` |
| `Y₁` | `s₁`, then `s₂ = s₁ + Σᵢ \|H(Y₁)[i]−Y₂[i]\|` |
| `Z` | `s_z = (3/4)s₀ + (1/4)s₂ + Σᵢ \|((3/4)X+(1/4)Y₂)[i]−Z[i]\|` |

Each row encloses the inputs of the two exact paths, one starting at
`qₖ₋₁` and one at `X`. Apply contraction to the pair at each checked
stage. Between stages, applying contraction against the native FE input
also justifies the stage rectangle via its exact local defect. The
positive exact blends give a factor at most 1 for the difference between
the two exact SSPRK3 outputs. These intermediate radii establish the
guard premises. The propagated radius uses the whole-step `δₖ` specified
above, including the native final blend. Using the full unweighted L¹ radius
in every cell is conservative. As the grid is refined, the resulting rectangles
can become wider than needed even for similar component errors. A local guard
failure can therefore reflect the radius conversion as well as the dynamics.

## Trace and rejection obligations

The checker accepts a declared step count `K`, an initial array,
`dx`, a method, a budget and exactly `K` ordered records, each with a
`dt` word and one FE or five SSPRK3 output arrays. Use the previous
record's terminal output as the next input. Require matching dimensions,
word-accurate replay including signed zero, finite decoding and the
coefficient words in SSPRK3. Use `1 ≤ N,K ≤ 4096`, `N·K ≤ 262144`,
and a reduced budget numerator and denominator each of at most 2,048
bits. Report setup failures at prefix 0 and per-step failures at their
one-based prefix. A rejected record certifies neither itself nor any
later prefix. An accepted complete trace covers exactly the declared
records. Trace/provenance evidence must separately bind that coverage
to the executed native run.

The implementation will add new checker, proof and replay modules.
Reuse the existing kernels, decode, stage order and checker semantics.
A compiled replay must record actual consumed stage words and timesteps,
the method, executable digest, revision and toolchain. The native
interpretation assumes faithful compiled execution, machine word
recovery and provenance, as in E1P/E1S. E1W-B is an offline compiled-replay
certificate. Case-file integration is deferred to an E1W-B case-file follow-up
that would bind the offline checker to actual `fv1d` runs and capture all
five native SSPRK3 stage-output arrays per timestep using the E1S trace order.

| ID | Proposed obligation and main check |
| --- | --- |
| E1W-B-1 | Prove local FE order and weighted L¹ contraction on the checked product box. Cover ties, signed crossings, aliased stencils and mixed high/low CFL traces using invariant retention. Include a counterexample to relying on the CFL cap alone. |
| E1W-B-2 | Prove rational replay refines the real step and word replay binds the native trace. Prove stage-local rectangle inclusion and the exact Shu–Osher contraction. Bind `δₖ` to the native step, including coefficient rounding. |
| E1W-B-3 | Prove the error-only checker gives both prefix bounds and fails closed on malformed, nonfinite, over-budget or failed-guard inputs. |
| E1W-B-4 | Replay exact positive and negative controls and both fixed long-horizon fixtures. Record checker cost and the accepted or failing prefix. |

## Fixed independent freeze gate

The fixed qualification matrix requests at least **1,000 accepted steps at
planning CFL 0.5** for both methods on both `N = 64` fixtures, under the
weighted error budget `2^-38` and with checker time **strictly below
60 seconds per run**. Use `dx = 1/64` on the unit periodic domain.

- **Sine.** Center-sample `1/2 + sin(2πx)` in binary64, following the
  E1W Burgers study.
- **Discontinuous square wave.** Use `+1` in the first 32 cells and `−1`
  in the last 32. The two jumps include the periodic seam. This fixture
  exercises dynamics distinct from the smooth sine initialization.
- **Rough negative control.** Set `w₀[i] = ((37i mod 17)−8)/8`, with
  zero-based `i`. Request a 1,000-step FE replay under the same budget,
  width and planning CFL. The gate requires `contraction-guard` at prefix
  1 with no accepted step. Passing the global half-CFL cap alone does
  not certify the trace.

Plan one fixed timestep as `0.5·dx/A` in binary64. If it rounds above
the cap, reduce it by one predecessor word and check the exact decoded
inequality. Bind the actual word throughout. On both nonsine fixtures this
is exactly `1/128`. The checker uses only the decoded initial words.
The sine library call is fixture generation. The result map pins the recorded initial words and actual timestep words
for the gate replays. The experiment times the
checking of one complete record sequence including word replay and
excludes generating the native records. Report the accepted prefix,
first failure if any, weighted bound, per-cell corollary and checker
seconds for each run. These figures are proposal evidence. Freeze
review and subsequent Lean soundness and compiled replay are separate
checkpoints.

Exact controls cover two different timestep words at the E1P CFL,
an agreeing exact high-CFL FE step with ties, aliased one- and two-cell
plateaus, switch back to the
shared guard, a high-CFL rectangle that fails the center guard,
a decoded timestep just over the cap, coefficient or stage-word
tampering, nonfinite and malformed traces, signed zero, equality at
the budget and failure with a tighter budget. The box counterexample
uses `[-1,2,-1]` with `dt/dx=1/4`. Its initial `A=2` meets the
global cap, while the central slope bound fails. Compare it to
`[-1,7/4,-1]` at the same timestep. The lower ordered input has a
larger center output and the unweighted L¹ distance increases.

```sh
python3 benchmarks/ReviewCases/e1w_b_burgers_oracle.py
python3 benchmarks/ReviewCases/e1w_b_burgers_oracle.py \
  --measure --details e1w-b-prefixes.jsonl
```

The hosted oracle at `d63ce53859eb9022dbda95e802f1f0ec6ef96e75` completed the exact controls and
produced the following measurements on Python 3.14.4, Linux x86_64, AMD EPYC 7763 64-Core Processor.
All four acceptance runs meet the fixed gate. The rough row gives the required
first-step rejection. Both bound columns are absent for that row because it has
no accepted step.

| Fixture | Method | Accepted prefix | Failure | Weighted bound | Per-cell bound | Checker s |
| --- | --- | ---: | --- | ---: | ---: | ---: |
| sine | fe | 1000 | — | 2.1637381e-14 | 1.3847924e-12 | 4.182 |
| sine | ssprk3 | 1000 | — | 4.0331333e-14 | 2.5812053e-12 | 21.493 |
| square | fe | 1000 | — | 5.0581946e-15 | 3.2372445e-13 | 4.105 |
| square | ssprk3 | 1000 | — | 1.0341923e-14 | 6.6188307e-13 | 18.336 |
| rough | fe | 0 | contraction-guard@1 | — | — | 0.001 |

The exact replay artifact records the initial and timestep words and the three
rational outputs at each accepted prefix in the order `[rₖ, rₖ/dx, δₖ]`.
The artifact digest reported by Actions is `sha256:f0f6def527519098cd1812564694ae4bab27642dad8041fddd59c6e3b0c91b89`.
[Hosted freeze replay](https://github.com/rois1995/CFD_Lean/actions/runs/47408833283/job/145306567276) · [Exact prefix artifact](https://github.com/rois1995/CFD_Lean/actions/runs/47408833283/artifacts/15882235125)
