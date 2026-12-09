# E1W study of interval wrapping

**Only the exactly recognized dyadic E1E contact wave reaches 1,000 steps.**
At p = 80 that 64-cell fixture certifies 1,000 steps at CFL 0.5 in
4.437 s for FE and 11.283 s for SSPRK3. Both p = 112 runs also pass.
The scope that generalizes is full-box centering. On the same fixture at
p = 80 it accepts 52 FE and 41 SSPRK3 steps, versus 18 and 10 for the naive
checker. This is roughly 3–4 times the baseline horizon and falls short of
the 1,000-step production target.

The fixed qualification target is 1,000 accepted steps at planning CFL 0.5 on the
64-cell density wave for **both** FE and SSPRK3, with component width at most
`2^-48`, discrepancy at most `2^-38` and checker time strictly below 60 seconds
per run. The same budgets apply to every row below.

## Reference trajectory and measurement

The study is based on `develop` at `cccad65b92782cae416eb73b9b355e77000a7a3e`.
That commit merged the MD-BURGERS-2D proposal and follows the E1E freeze in #139 and
implementation in #140. The accepted E1E oracle, fixtures and proofs govern the comparison.
[E1E freeze review](../reviews/E1E/Contract_Freeze.md) ·
[PR #139](https://github.com/rois1995/CFD_Lean/pull/139) ·
[E1E acceptance](../reviews/E1E/Acceptance.md)

Let `q₀` be the decoded binary64 initial state, `qₖ = Tₖ(qₖ₋₁)` the exact-real
discrete trajectory, and `wₖ` the decoded binary64 successor. The real map `Tₖ`
uses the same decoded `dx`, actual `dtₖ` and Euler `gamma` as the native step.
Its SSPRK3 coefficients are the exact rational Shu–Osher coefficients. The
word-ordered binary64 replay generates the native records before each timed check.
The checker replays and compares the words, then computes the
enclosure and checks the budgets. Times sum those timed checks through the first
failure or the requested end. The scope of the study is the Python replay. A
compiled driver trace would additionally require E1E's native execution, word
recovery and provenance assumptions. The discrepancy is arithmetic error at
decoded inputs. Initialization and PDE discretization error are outside its scope.
[E1E proof and replay map](E1E.md)

The Euler fixtures use the E1E center-sampled polynomial density wave and the
periodic shock tube. The `reference-wave` rows use the repository's periodic
Euler sine benchmark at `N = 64` and planning CFL 0.5, with binary64 evaluation
of the documented cell-average formula at time zero. The low-CFL requests are
the E1E checkpoint counts
`(N,K) = (16,8), (64,16)` at 0.01 for the wave and `(16,6)` at 0.03 for the
shock. All production-CFL rows request 1,000 steps. The pinned oracles supply
the naive one-step interval maps. The study's common streaming loop removes the
pinned trace-size cap of 256 steps and records width and discrepancy even at a
budget rejection. Its in-process grid selection evaluates the same Euler map at
`p = 80` and `p = 112`. All certificate calculations use exact rational
arithmetic and integer square roots. The trigonometric initializers and planning
timesteps use binary64 to produce input words. Display conversions and timings
also use floating point.
[Repository benchmark](../benchmarks/fv1d/euler-density-wave.json) ·
[Cell-average formula](../benchmarks/fv1d/README.md) ·
[E1E oracle](../benchmarks/ReviewCases/e1e_euler_oracle.py) ·
[E1I-B oracle](../benchmarks/ReviewCases/e1i_burgers_oracle.py) ·
[Study oracle](../benchmarks/ReviewCases/e1w_study_oracle.py)

Each row gives the last accepted prefix and, if applicable, the first failure.
Maxima include the first measured failing prefix, or all measured prefixes for
the two diagnostic continuation rows. For the naive and centered rows, growth
is the range of consecutive width ratios with nonzero denominator, with the
geometric factor from the first to last measured width in parentheses. Restart
rows give the range of certified per-step Lipschitz bounds, including the
composed SSPRK3 bound, and the maximum local defect in the propagation norm.
The replay artifact contains each measured prefix as exact rational strings
in the order `[width, bound, width ratio, Lipschitz bound, local defect]`.

## Burgers control

The first measurement uses the repository's sine `0.5 + sin(2π(i+1/2)/N)`
at `N = 64`. It plans `dt = CFL·dx/A` with `A = max |w₀|`, and moves
the rounded timestep down one binary64 word if the exact decoded inequality
would otherwise fail. The propagation norm is `sumᵢ |qᵢ-wᵢ|`, equal to the
E1P weighted L¹ norm divided by `dx` on this uniform grid. An error bound
`r` therefore gives the per-cell box `wₖ ± r` and width `2r`. The
local defect comes from exact rational FE or whole-step SSPRK3 evaluated at
`wₖ₋₁`, including the rounding of the native SSPRK3 coefficients. With
contraction, the recurrence adds this defect to `r`.
[Burgers sine specification](../specifications/Burgers-E0.md) ·
[E1P](E1P.md) · [E1S](E1S.md)

E1P/E1S prove shared-box contraction under `4A·dt ≤ dx`. B1/B2 establish
bounds and TVD at the larger CFL `2A·dt ≤ dx`. At planning CFL 0.5 the
study checks the missing monotonicity premise locally. Neighbor derivatives
have the required signs by B1 flux monotonicity. For the center `b` with
neighbors `a,c`, the derivative of outgoing minus incoming flux with
respect to `b` is
`[α(b,c)+α(a,b)+(b-c)∂ᵦα(b,c)+(b-a)∂ᵦα(a,b)]/2`
where `α(x,y)=max(|x|,|y|)`. Each speed derivative is zero when the neighbor
strictly dominates, and otherwise is enclosed by zero and the possible
signs of `b`. The checker uses rational endpoint bounds to verify that this
flux derivative times `dt/dx` is at most 1 throughout the box. Conservation
and the E1P pointwise minimum/maximum argument then give L¹ contraction on the
box. The SSPRK3 checks use stage-local boxes around the native intermediate
stages. The intermediate stage defects and exact blend weights enclose both
exact paths being compared, so the FE contractions compose with constant 1.
At CFL 0.25 the companion uses the existing E1P/E1S shared-box hypotheses.
[B1 bounds and monotone flux](Burgers-B1.md) · [B2 SSP retention](Burgers-B2.md) ·
[Order-to-contraction proof](../CFDLean/Time/L1Contraction.lean)

| Case | Method | N | Planning CFL | p | Technique | Accepted prefix and first failure | Max width | Max discrepancy | Growth per step | Max local defect | Checker s |
| --- | --- | ---: | ---: | ---: | --- | --- | ---: | ---: | --- | ---: | ---: |
| sine | fe | 64 | 0.5 | 80 | naive | 20; width-budget@21 | 8.06014e-15 | 4.10027e-15 | 2.85123..4 (2.98938) | — | 0.180 |
| sine | fe | 64 | 0.5 | 80 | c | 1; width-budget@2 | 7.43936e-15 | 3.71968e-15 | 1..1 | 2.10235e-15 | 0.005 |
| sine | fe | 64 | 0.5 | 80 | c continued | 1; width-budget@2 (1000 measured) | 2.76958e-12 | 1.38479e-12 | 1..1 | 2.33678e-15 | 2.378 |
| sine | fe | 64 | 0.5 | 112 | naive | 42; width-budget@43 | 4.4406e-15 | 2.5945e-15 | 2.62081..7 (2.89081) | — | 0.394 |
| sine | fe | 64 | 0.5 | 112 | c | 1; width-budget@2 | 7.43936e-15 | 3.71968e-15 | 1..1 | 2.10235e-15 | 0.005 |
| sine | ssprk3 | 64 | 0.5 | 80 | naive | 11; width-budget@12 | 5.96107e-15 | 3.95218e-15 | 5.92595..7.14286 (6.19389) | — | 0.330 |
| sine | ssprk3 | 64 | 0.5 | 80 | c | 0; width-budget@1 | 6.53713e-15 | 3.26856e-15 | 1..1 | 3.26856e-15 | 0.011 |
| sine | ssprk3 | 64 | 0.5 | 80 | c continued | 0; width-budget@1 (1000 measured) | 5.16241e-12 | 2.58121e-12 | 1..1 | 4.3463e-15 | 12.901 |
| sine | ssprk3 | 64 | 0.5 | 112 | naive | 24; width-budget@25 | 6.44016e-15 | 4.75291e-15 | 5.41345..7.08333 (5.86874) | — | 0.738 |
| sine | ssprk3 | 64 | 0.5 | 112 | c | 0; width-budget@1 | 6.53713e-15 | 3.26856e-15 | 1..1 | 3.26856e-15 | 0.010 |
| sine | fe | 64 | 0.25 | 80 | naive | 31; width-budget@32 | 4.65777e-15 | 2.92857e-15 | 1.93798..3 (2.01755) | — | 0.268 |
| sine | fe | 64 | 0.25 | 80 | c | 0; width-budget@1 | 3.80976e-15 | 1.90488e-15 | 1..1 | 1.90488e-15 | 0.001 |
| sine | fe | 64 | 0.25 | 112 | naive | 66; width-budget@67 | 4.5975e-15 | 2.30879e-15 | 1.86271..4 (1.96609) | — | 0.605 |
| sine | fe | 64 | 0.25 | 112 | c | 0; width-budget@1 | 3.80976e-15 | 1.90488e-15 | 1..1 | 1.90488e-15 | 0.001 |
| sine | ssprk3 | 64 | 0.25 | 80 | naive | 21; width-budget@22 | 7.00634e-15 | 4.91465e-15 | 2.55308..3.5 (2.66157) | — | 0.649 |
| sine | ssprk3 | 64 | 0.25 | 80 | c | 0; width-budget@1 | 7.324e-15 | 3.662e-15 | 1..1 | 3.662e-15 | 0.008 |
| sine | ssprk3 | 64 | 0.25 | 112 | naive | 45; width-budget@46 | 5.86983e-15 | 5.94659e-15 | 2.45595..3.5 (2.57487) | — | 1.392 |
| sine | ssprk3 | 64 | 0.25 | 112 | c | 0; width-budget@1 | 7.324e-15 | 3.662e-15 | 1..1 | 3.662e-15 | 0.006 |

The `continued` rows measure propagation through 1,000 steps after recording
the original width rejection. Both retain `L = 1` and stay within the error
budget at step 1,000. Their cellwise width still fails. Contraction makes the
accumulated bound a sum of observed defects. The conversion from an L¹ bound
to a uniform cell box and the strict width budget explain why this restart
control accepts fewer steps than the naive interval baseline.

## Euler methods and certificate statements

### (a) Centered FE and SSPRK3

On an audited FE input box `X`, take its exact rational midpoint `m`.
Every line segment in `X` stays in the audited set with density and pressure
at least `2^-24`. The Euler primitives and the positive square root are
smooth there. Along a segment, `abs(u)` uses slope `+1` or `-1` on
strictly signed boxes and `[-1,1]` where zero is possible. For the face
speed `max(sL,sR)`, a strictly winning branch supplies the derivative.
Where neither wins strictly, the hull of the left and right derivatives
includes every selection, using zero for inactive slots. These locally
Lipschitz operations are absolutely continuous along the segment. Their
almost-everywhere derivatives suffice for integration, including along
segments that stay on a tie.

The periodic stencil Jacobian is formed for the **whole FE update**. The
identity and the two face contributions to a center entry are combined
before taking an absolute bound. Integrating each row between `m` and
`x ∈ X` gives `E(x) ∈ E(m) + J(X)(X−m)`. The checker encloses
`E(m)` with E1E point interval evaluation and adds the per-row sum of
`sup |Jᵢⱼ| · radius(Xⱼ)`, using exact rationals with one outward round of
the resulting endpoints. For SSPRK3 it applies this procedure to each FE
stage and interval affine combinations to the two blends.

An accepted prefix certifies `qₖ ∈ Xₖ` componentwise. The endpoint
distance to `wₖ` bounds `||qₖ − wₖ||∞`. This is the E1E trajectory
claim with tighter stage enclosure arithmetic and the same two budget
tests.

### (a) Centered on the exact affine contact family

The density-wave inputs also admit a shorter proof on an invariant family.
The checker recovers exact rational velocity `v` and internal energy `e₀`
from the decoded inputs and verifies that every cell is exactly
`(ρ, vρ, e₀ + κρ)`, with `κ = v²/2` and pressure `P = (gamma−1)e₀`.
On this family, the momentum flux is `v` times the mass flux plus the
constant `P`. The energy flux is `κ` times the mass flux plus
`v(e₀+P)`. The affine constants cancel in the FE flux differences.
Each SSPRK3 blend has coefficients summing to 1, so it preserves the same
relations. The local binary64 states may drift from this family. They
are replayed with the full ordered kernel, and the final bound compares
all three decoded components to the projected enclosure.

For left and right densities `a,b`, the reduced numerical mass flux is
`H(a,b) = [v(a+b) + α(a−b)]/2`, with
`α = |v| + sqrt(gamma·P/min(a,b))`. The speed comes from the smaller
density, with either branch usable at equality. Let `ℓ` be the minimum
box endpoint, `d` an upper bound on `sqrt(gamma·P/ℓ)/(2ℓ)`, and `J`
the maximum face jump over the density boxes. The two neighbor Jacobian
entries of the scalar FE map are nonnegative. On an active speed branch,
the derivative of the speed is nonpositive and its density is the smaller
one, which gives `∂H/∂a ≥ 0` and `∂H/∂b ≤ 0`. The center entry is
nonnegative when
`(dt/dx)(|v| + sqrt(gamma·P/ℓ) + d·J) ≤ 1`, which is checked at each
stage with outward endpoints. The sum of that row equals the derivative
along a common translation of the three stencil densities. Translation
uses the same speed derivative on both branches at a tie. The physical
terms cancel between the two faces, so the scalar row norm is at most
`1 + (dt/dx)·d·J`. This calculation preserves cancellations before
bounding the norm.

The midpoint step uses outward square roots at the decoded rational
midpoints. The checker adds the row-norm bound times the largest density
radius and rounds outward. It repeats the procedure at each FE stage.
The full stage enclosure is the affine image of the density box, with
density and pressure subject to the E1E margins. Every accepted prefix
certifies that the same exact-real trajectory stays on the affine family,
and obtains the E1E Cartesian component enclosure and discrepancy bound
by projecting that set.

At the E1E cell centers, the dyadic polynomial densities with `v = 1/4` and
`gamma = 2` make `1 + ρ/32` exactly representable. The exact equality check
also recognizes the reviewed `gamma = 1.4` version of that profile. It rejects
the polynomial with `v = 0.3` and the center-sampled sine with either `v = 1/4`
or `v = 2`. For the measured 64-cell repository benchmark, the decoded
`E − 2ρ` values differ by `2^-52` in the replay, so there is no common
`e₀`. The benchmark's original four-cell snapshot is dyadic and is
recognized. The 64-cell benchmark and shock-tube rows use full-box centering.

### (c) Per-step restart at the native state

Use the unscaled maximum norm over all cells and conserved components.
Given `||qₖ₋₁−wₖ₋₁||∞ ≤ rₖ₋₁`, evaluate the Euler FE Jacobian on the
outward box `wₖ₋₁ ± rₖ₋₁`. The same segment argument gives an FE
Lipschitz bound equal to the maximum interval row sum
`maxᵢ Σⱼ sup |Jᵢⱼ|`. For SSPRK3, centered FE hulls and interval blends
enclose the inputs of both exact paths at each stage. If the three FE
bounds are `L₁,L₂,L₃`, triangle inequalities for the blends give
`L = 1/3 + (2/3)L₃(3/4 + L₂L₁/4)`. Every FE input box must pass
the E1E density and pressure margins.

Compute the local defect `δₖ` by interval evaluation of `Tₖ` from the
singleton decoded native input and taking the maximum endpoint distance to
`wₖ`. Starting at `r₀=0`, outward-round `Lₖrₖ₋₁+δₖ` on the dyadic grid.
The triangle inequality then proves `||qₖ−wₖ||∞ ≤ rₖ` and the certificate
returns `qₖ ∈ wₖ ± rₖ` for every accepted prefix. This implies the same
E1E claim. Its output width is `2rₖ`, including the cost of representing
the accumulated binary64 discrepancy inside a native-centered box.

## Euler measurements

| Case | Method | N | Planning CFL | p | Technique | Accepted prefix and first failure | Max width | Max discrepancy | Growth per step | Max local defect | Checker s |
| --- | --- | ---: | ---: | ---: | --- | --- | ---: | ---: | --- | ---: | ---: |
| wave | fe | 16 | 0.01 | 80 | naive | 8 | 1.07533e-23 | 4.00126e-16 | 1.125..3 (1.44256) | — | 0.044 |
| wave | fe | 16 | 0.01 | 80 | a | 8 | 1.98523e-23 | 4.00126e-16 | 1.14286..5 (1.57461) | — | 0.241 |
| wave | fe | 16 | 0.01 | 80 | c | 8 | 1.80251e-15 | 9.01253e-16 | 1.01478..1.01478 | 1.11143e-16 | 0.233 |
| wave | fe | 16 | 0.01 | 112 | naive | 8 | 2.31112e-33 | 4.00126e-16 | 1.14286..3 (1.42616) | — | 0.046 |
| wave | fe | 16 | 0.01 | 112 | a | 8 | 4.42964e-33 | 4.00126e-16 | 1.15..5 (1.56507) | — | 0.252 |
| wave | fe | 16 | 0.01 | 112 | c | 8 | 1.80251e-15 | 9.01253e-16 | 1.01478..1.01478 | 1.11143e-16 | 0.248 |
| wave | ssprk3 | 16 | 0.01 | 80 | naive | 8 | 5.62483e-23 | 1.33747e-15 | 1.1875..2 (1.35761) | — | 0.146 |
| wave | ssprk3 | 16 | 0.01 | 80 | a | 8 | 6.03842e-23 | 1.33747e-15 | 1.14062..2.11111 (1.34855) | — | 0.735 |
| wave | ssprk3 | 16 | 0.01 | 80 | c | 6; width-budget@7 | 4.1542e-15 | 2.0771e-15 | 1.01489..1.01489 | 3.57714e-16 | 0.732 |
| wave | ssprk3 | 16 | 0.01 | 112 | naive | 8 | 1.32889e-32 | 1.33747e-15 | 1.16949..2 (1.36044) | — | 0.155 |
| wave | ssprk3 | 16 | 0.01 | 112 | a | 8 | 1.40593e-32 | 1.33747e-15 | 1.14545..2 (1.34855) | — | 0.778 |
| wave | ssprk3 | 16 | 0.01 | 112 | c | 6; width-budget@7 | 4.1542e-15 | 2.0771e-15 | 1.01489..1.01489 | 3.57714e-16 | 0.798 |
| wave | fe | 64 | 0.01 | 80 | naive | 16 | 2.56426e-23 | 7.62892e-16 | 1.07692..1.66667 (1.20048) | — | 0.340 |
| wave | fe | 64 | 0.01 | 80 | a | 16 | 4.21862e-23 | 7.62892e-16 | 1.0625..2.5 (1.24099) | — | 1.904 |
| wave | fe | 64 | 0.01 | 80 | c | 14; width-budget@15 | 3.67277e-15 | 1.83639e-15 | 1.01483..1.01483 | 1.11126e-16 | 1.781 |
| wave | fe | 64 | 0.01 | 112 | naive | 16 | 5.5852e-33 | 7.62892e-16 | 1.05882..3 (1.25168) | — | 0.381 |
| wave | fe | 64 | 0.01 | 112 | a | 16 | 9.62965e-33 | 7.62892e-16 | 1.06383..5 (1.29797) | — | 2.030 |
| wave | fe | 64 | 0.01 | 112 | c | 14; width-budget@15 | 3.67277e-15 | 1.83639e-15 | 1.01483..1.01483 | 1.11126e-16 | 1.851 |
| wave | ssprk3 | 64 | 0.01 | 80 | naive | 16 | 1.36485e-22 | 2.50929e-15 | 1.09272..1.875 (1.22356) | — | 1.160 |
| wave | ssprk3 | 64 | 0.01 | 80 | a | 16 | 1.25731e-22 | 2.50929e-15 | 1.06818..1.9 (1.19892) | — | 5.875 |
| wave | ssprk3 | 64 | 0.01 | 80 | c | 5; width-budget@6 | 3.97117e-15 | 1.98559e-15 | 1.01494..1.01494 | 3.47023e-16 | 2.465 |
| wave | ssprk3 | 64 | 0.01 | 112 | naive | 16 | 3.19704e-32 | 2.50929e-15 | 1.0942..2 (1.22406) | — | 1.245 |
| wave | ssprk3 | 64 | 0.01 | 112 | a | 16 | 2.94667e-32 | 2.50929e-15 | 1.07377..2.11111 (1.2079) | — | 6.262 |
| wave | ssprk3 | 64 | 0.01 | 112 | c | 5; width-budget@6 | 3.97117e-15 | 1.98559e-15 | 1.01494..1.01494 | 3.47023e-16 | 2.680 |
| shock | fe | 16 | 0.03 | 80 | naive | 6 | 1.98523e-23 | 3.7212e-16 | 1.5..2 (1.64375) | — | 0.033 |
| shock | fe | 16 | 0.03 | 80 | a | 6 | 2.31611e-23 | 3.7212e-16 | 1.4..3 (1.69522) | — | 0.176 |
| shock | fe | 16 | 0.03 | 80 | c | 6 | 3.23593e-15 | 1.61797e-15 | 1.13202..1.40982 | 1.76101e-16 | 0.178 |
| shock | fe | 16 | 0.03 | 112 | naive | 6 | 4.62223e-33 | 3.7212e-16 | 1.33333..2 (1.64375) | — | 0.034 |
| shock | fe | 16 | 0.03 | 112 | a | 6 | 5.77779e-33 | 3.7212e-16 | 1.30435..3 (1.71877) | — | 0.180 |
| shock | fe | 16 | 0.03 | 112 | c | 6 | 3.23593e-15 | 1.61797e-15 | 1.13202..1.40982 | 1.76101e-16 | 0.183 |
| shock | ssprk3 | 16 | 0.03 | 80 | naive | 6 | 9.51258e-23 | 1.38749e-15 | 1.38554..2.1 (1.62982) | — | 0.112 |
| shock | ssprk3 | 16 | 0.03 | 80 | a | 6 | 8.76811e-23 | 1.38749e-15 | 1.30864..2.2 (1.60347) | — | 0.558 |
| shock | ssprk3 | 16 | 0.03 | 80 | c | 3; width-budget@4 | 3.76577e-15 | 1.88289e-15 | 1.14352..1.48155 | 4.62899e-16 | 0.419 |
| shock | ssprk3 | 16 | 0.03 | 112 | naive | 6 | 2.36889e-32 | 1.38749e-15 | 1.39773..2.22222 (1.68707) | — | 0.118 |
| shock | ssprk3 | 16 | 0.03 | 112 | a | 6 | 1.86815e-32 | 1.38749e-15 | 1.27632..2 (1.57527) | — | 0.591 |
| shock | ssprk3 | 16 | 0.03 | 112 | c | 3; width-budget@4 | 3.76577e-15 | 1.88289e-15 | 1.14352..1.48155 | 4.62899e-16 | 0.444 |
| wave | fe | 16 | 0.5 | 80 | naive | 18; width-budget@19 | 6.94301e-15 | 3.54128e-15 | 3.27585..5.5 (3.42457) | — | 0.107 |
| wave | fe | 16 | 0.5 | 80 | a | 52; width-budget@53 | 3.91739e-15 | 2.2138e-15 | 1.45094..5 (1.51452) | — | 1.622 |
| wave | fe | 16 | 0.5 | 80 | c | 4; width-budget@5 | 4.85973e-15 | 2.42987e-15 | 1.73593..1.73904 | 1.47147e-16 | 0.145 |
| wave | fe | 16 | 0.5 | 112 | naive | 37; width-budget@38 | 1.08946e-14 | 5.65881e-15 | 3.27011..6 (3.35519) | — | 0.226 |
| wave | fe | 16 | 0.5 | 112 | a | 112; width-budget@113 | 4.56542e-15 | 2.58503e-15 | 1.45072..5 (1.48014) | — | 3.691 |
| wave | fe | 16 | 0.5 | 112 | c | 4; width-budget@5 | 4.85973e-15 | 2.42987e-15 | 1.73593..1.73904 | 1.47147e-16 | 0.163 |
| wave | ssprk3 | 16 | 0.5 | 80 | naive | 10; width-budget@11 | 1.58781e-14 | 8.67096e-15 | 7.93297..9.3125 (8.08924) | — | 0.228 |
| wave | ssprk3 | 16 | 0.5 | 80 | a | 41; width-budget@42 | 3.56523e-15 | 5.05584e-15 | 1.56775..2.91667 (1.61684) | — | 3.992 |
| wave | ssprk3 | 16 | 0.5 | 80 | c | 3; width-budget@4 | 7.66933e-15 | 3.83466e-15 | 2.07396..2.0786 | 2.86256e-16 | 0.424 |
| wave | ssprk3 | 16 | 0.5 | 112 | naive | 21; width-budget@22 | 2.77602e-14 | 1.53213e-14 | 7.87997..9.1875 (7.99103) | — | 0.450 |
| wave | ssprk3 | 16 | 0.5 | 112 | a | 91; width-budget@92 | 4.89228e-15 | 9.04903e-15 | 1.56781..2.91667 (1.58994) | — | 9.029 |
| wave | ssprk3 | 16 | 0.5 | 112 | c | 3; width-budget@4 | 7.66933e-15 | 3.83466e-15 | 2.07396..2.0786 | 2.86256e-16 | 0.445 |
| wave | fe | 64 | 0.5 | 80 | naive | 18; width-budget@19 | 7.83578e-15 | 4.0908e-15 | 3.29803..6 (3.44767) | — | 0.419 |
| wave | fe | 64 | 0.5 | 80 | a | 52; width-budget@53 | 4.5782e-15 | 2.47566e-15 | 1.45628..5 (1.51907) | — | 6.458 |
| wave | fe | 64 | 0.5 | 80 | c | 4; width-budget@5 | 5.6234e-15 | 2.8117e-15 | 1.74123..1.74152 | 1.64128e-16 | 0.583 |
| wave | fe | 64 | 0.5 | 112 | naive | 36; width-budget@37 | 3.79011e-15 | 2.29703e-15 | 3.28349..6 (3.36963) | — | 0.852 |
| wave | fe | 64 | 0.5 | 112 | a | 111; width-budget@112 | 4.56822e-15 | 2.49302e-15 | 1.45472..5 (1.48538) | — | 14.416 |
| wave | fe | 64 | 0.5 | 112 | c | 4; width-budget@5 | 5.6234e-15 | 2.8117e-15 | 1.74123..1.74152 | 1.64128e-16 | 0.610 |
| wave | ssprk3 | 64 | 0.5 | 80 | naive | 10; width-budget@11 | 1.72271e-14 | 9.50238e-15 | 7.97581..9.5625 (8.15548) | — | 0.798 |
| wave | ssprk3 | 64 | 0.5 | 80 | a | 41; width-budget@42 | 4.32735e-15 | 5.24437e-15 | 1.57637..2.69231 (1.62133) | — | 15.468 |
| wave | ssprk3 | 64 | 0.5 | 80 | c | 2; width-budget@3 | 3.82156e-15 | 1.91078e-15 | 2.08404..2.08433 | 2.79412e-16 | 1.267 |
| wave | ssprk3 | 64 | 0.5 | 112 | naive | 20; width-budget@21 | 4.2953e-15 | 3.6724e-15 | 7.95515..9.5625 (8.07629) | — | 1.652 |
| wave | ssprk3 | 64 | 0.5 | 112 | a | 90; width-budget@91 | 4.69405e-15 | 8.74318e-15 | 1.57386..2.69231 (1.596) | — | 35.801 |
| wave | ssprk3 | 64 | 0.5 | 112 | c | 2; width-budget@3 | 3.82156e-15 | 1.91078e-15 | 2.08404..2.08433 | 2.79412e-16 | 1.308 |
| shock | fe | 16 | 0.5 | 80 | naive | 14; width-budget@15 | 7.69065e-15 | 3.99297e-15 | 3.54677..9 (4.76372) | — | 0.082 |
| shock | fe | 16 | 0.5 | 80 | a | 42; width-budget@43 | 5.37958e-15 | 2.75506e-15 | 1.46548..5.66667 (1.66835) | — | 1.301 |
| shock | fe | 16 | 0.5 | 80 | c | 2; width-budget@3 | 4.23403e-15 | 2.11701e-15 | 3.20027..4.07521 | 1.02012e-16 | 0.084 |
| shock | fe | 16 | 0.5 | 112 | naive | 32; width-budget@33 | 4.94692e-15 | 2.54664e-15 | 3.0941..8.5 (3.95499) | — | 0.200 |
| shock | fe | 16 | 0.5 | 112 | a | 96; width-budget@97 | 4.1537e-15 | 2.39461e-15 | 1.4657..6 (1.57855) | — | 3.149 |
| shock | fe | 16 | 0.5 | 112 | c | 2; width-budget@3 | 4.23403e-15 | 2.11701e-15 | 3.20027..4.07521 | 1.02012e-16 | 0.087 |
| shock | ssprk3 | 16 | 0.5 | 80 | naive | 7; width-budget@8 | 3.60217e-14 | 1.85063e-14 | 17.7609..20.9624 (19.1565) | — | 0.150 |
| shock | ssprk3 | 16 | 0.5 | 80 | a | 32; width-budget@33 | 5.75598e-15 | 5.5134e-15 | 1.61485..2.92593 (1.83168) | — | 3.136 |
| shock | ssprk3 | 16 | 0.5 | 80 | c | 1; width-budget@2 | 7.18185e-15 | 3.59093e-15 | 12.9019..16.1576 | 2.62335e-16 | 0.208 |
| shock | ssprk3 | 16 | 0.5 | 112 | naive | 16; width-budget@17 | 1.27735e-14 | 7.77473e-15 | 6.83976..20.47 (13.9299) | — | 0.345 |
| shock | ssprk3 | 16 | 0.5 | 112 | a | 76; width-budget@77 | 5.43464e-15 | 8.15345e-15 | 1.61495..3.08333 (1.72889) | — | 7.808 |
| shock | ssprk3 | 16 | 0.5 | 112 | c | 1; width-budget@2 | 7.18185e-15 | 3.59092e-15 | 12.9019..16.1576 | 2.62335e-16 | 0.211 |

### Repository periodic density wave

| Case | Method | N | Planning CFL | p | Technique | Accepted prefix and first failure | Max width | Max discrepancy | Growth per step | Max local defect | Checker s |
| --- | --- | ---: | ---: | ---: | --- | --- | ---: | ---: | --- | ---: | ---: |
| reference-wave | fe | 64 | 0.5 | 80 | naive | 14; width-budget@15 | 4.86232e-15 | 2.9344e-15 | 4.32636..7.33333 (4.61023) | — | 0.418 |
| reference-wave | fe | 64 | 0.5 | 80 | a | 68; width-budget@69 | 4.06273e-15 | 3.24393e-15 | 1.31373..3.33333 (1.36616) | — | 9.338 |
| reference-wave | fe | 64 | 0.5 | 80 | c | 2; width-budget@3 | 5.68306e-15 | 2.84153e-15 | 2.05192..2.05414 | 4.01901e-16 | 0.377 |
| reference-wave | fe | 64 | 0.5 | 112 | naive | 30; width-budget@31 | 1.391e-14 | 7.3634e-15 | 4.2283..10.5 (4.48665) | — | 0.804 |
| reference-wave | fe | 64 | 0.5 | 112 | a | 150; width-budget@151 | 3.64495e-15 | 3.30549e-15 | 1.30332..5 (1.33816) | — | 22.264 |
| reference-wave | fe | 64 | 0.5 | 112 | c | 2; width-budget@3 | 5.68306e-15 | 2.84153e-15 | 2.05192..2.05414 | 4.01901e-16 | 0.397 |
| reference-wave | ssprk3 | 64 | 0.5 | 80 | naive | 7; width-budget@8 | 1.13859e-14 | 7.10156e-15 | 16.0776..22.3636 (17.0398) | — | 0.634 |
| reference-wave | ssprk3 | 64 | 0.5 | 80 | a | 56; width-budget@57 | 4.14815e-15 | 1.41286e-14 | 1.37022..2.38889 (1.41515) | — | 22.747 |
| reference-wave | ssprk3 | 64 | 0.5 | 80 | c | 1; width-budget@2 | 4.7108e-15 | 2.3554e-15 | 2.80015..2.80369 | 7.00175e-16 | 0.894 |
| reference-wave | ssprk3 | 64 | 0.5 | 112 | naive | 15; width-budget@16 | 1.07616e-14 | 7.73094e-15 | 16.0253..20.2941 (16.3826) | — | 1.397 |
| reference-wave | ssprk3 | 64 | 0.5 | 112 | a | 127; width-budget@128 | 3.5897e-15 | 3.06052e-14 | 1.35754..2.33333 (1.38628) | — | 57.057 |
| reference-wave | ssprk3 | 64 | 0.5 | 112 | c | 1; width-budget@2 | 4.7108e-15 | 2.3554e-15 | 2.80015..2.80369 | 7.00175e-16 | 0.956 |

At p = 80, full-box centering extends the benchmark's width-limited
prefix from 14 to 68 FE steps and from 7 to 56 SSPRK3 steps. The
first rejected centered prefix for each method still satisfies the
discrepancy budget.

### Affine contact variant

| Case | Method | N | Planning CFL | p | Technique | Accepted prefix and first failure | Max width | Max discrepancy | Growth per step | Max local defect | Checker s |
| --- | --- | ---: | ---: | ---: | --- | --- | ---: | ---: | --- | ---: | ---: |
| wave | fe | 16 | 0.01 | 80 | a contact | 8 | 6.61744e-24 | 4.00126e-16 | 1.14286..2 (1.3459) | — | 0.009 |
| wave | fe | 16 | 0.01 | 112 | a contact | 8 | 1.54074e-33 | 4.00126e-16 | 1.14286..2 (1.3459) | — | 0.010 |
| wave | ssprk3 | 16 | 0.01 | 80 | a contact | 8 | 1.98523e-23 | 1.33747e-15 | 1.14286..2 (1.3459) | — | 0.023 |
| wave | ssprk3 | 16 | 0.01 | 112 | a contact | 8 | 4.42964e-33 | 1.33747e-15 | 1.15..1.66667 (1.33774) | — | 0.025 |
| wave | fe | 64 | 0.01 | 80 | a contact | 16 | 1.32349e-23 | 7.62892e-16 | 1.06667..2 (1.20303) | — | 0.069 |
| wave | fe | 64 | 0.01 | 112 | a contact | 16 | 3.08149e-33 | 7.62892e-16 | 1.06667..2 (1.20303) | — | 0.074 |
| wave | ssprk3 | 64 | 0.01 | 80 | a contact | 16 | 3.97047e-23 | 2.50929e-15 | 1.06667..2 (1.20303) | — | 0.172 |
| wave | ssprk3 | 64 | 0.01 | 112 | a contact | 16 | 9.24446e-33 | 2.50929e-15 | 1.06667..2 (1.20303) | — | 0.188 |
| wave | fe | 16 | 0.5 | 80 | a contact | 1000 | 8.60268e-22 | 2.09406e-15 | 1.00096..3 (1.00698) | — | 1.155 |
| wave | fe | 16 | 0.5 | 112 | a contact | 1000 | 1.976e-31 | 2.09406e-15 | 1.00098..2 (1.00696) | — | 1.186 |
| wave | ssprk3 | 16 | 0.5 | 80 | a contact | 1000 | 2.36077e-21 | 5.82211e-14 | 1.0007..2 (1.00689) | — | 2.874 |
| wave | ssprk3 | 16 | 0.5 | 112 | a contact | 1000 | 5.59097e-31 | 5.82211e-14 | 1.00069..2.33333 (1.00691) | — | 3.156 |
| wave | fe | 64 | 0.5 | 80 | a contact | 1000 | 1.64195e-21 | 9.86781e-16 | 1.00101..2 (1.00763) | — | 4.437 |
| wave | fe | 64 | 0.5 | 112 | a contact | 1000 | 3.82105e-31 | 9.8678e-16 | 1.00101..2 (1.00763) | — | 4.825 |
| wave | ssprk3 | 64 | 0.5 | 80 | a contact | 1000 | 2.8455e-21 | 6.62893e-14 | 1.00066..2 (1.00708) | — | 11.283 |
| wave | ssprk3 | 64 | 0.5 | 112 | a contact | 1000 | 6.6329e-31 | 6.62893e-14 | 1.00059..2 (1.00708) | — | 12.331 |

For the 64-cell production wave, the full-box centered runs accept 52 FE
steps and 41 SSPRK3 steps at p = 80, rising to 111 and 90 at p = 112.
The geometric mean over the last five measured width ratios is about
1.455–1.456 for FE and 1.574–1.577 for SSPRK3. Extrapolating from width at
step 16 with those multipliers puts the width crossing near step 52–53
and 41–42 at p = 80, and 111–112 and 90–91 at p = 112, respectively.
At unchanged multipliers another 889 FE steps or 910 SSPRK3 steps would
cost roughly 481 or 596 more precision bits beyond p = 112. These are
width projections from the measured regime.

Restart accepts only four FE steps and two SSPRK3 steps at either
precision. The certified Euler Lipschitz multipliers are about 1.742
and 2.084 per step. A constant-multiplier recurrence with the largest
observed defect predicts about four and three steps to the width limit.
This certificate still amplifies the accumulated error exponentially,
in contrast to the Burgers sum of defects with L = 1. Higher interval
precision leaves the binary64 defect essentially unchanged.

The affine contact variant retains component widths of order `10^-21`
at p = 80 through 1,000 steps. Its observed whole-run geometric width
factors are about 1.008 for FE and 1.007 for SSPRK3, including the
first few rounding units. The final per-step ratios are much closer to
1. At p = 112 the widths drop by roughly 32 bits while the discrepancy
bounds remain set by the binary64 trajectory.

## Recommendation and prospective proof work

Use full-box technique (a) as the general short-horizon mode. Reserve the
affine contact reduction for exactly recognized dyadic contact inputs. The
1,000-step evidence is specific to the E1E dyadic fixture. The repository
sine benchmark is an off-family control, with its own shorter measured
horizons.

For a future proposal, consider an off-family qualification case such as the
periodic shock tube or a pressure-perturbed wave. That choice would test
whether a method extends beyond exact contacts. A separate owner decision is
whether a contractive scalar scheme may use a discrepancy-only certificate.
The Burgers L¹ control is evidence for studying that alternative, and the
monotone conservative contact map suggests an analogous L¹ argument under a
checked guard. Such a certificate would have a different guarantee from the
E1E component-width test. The study keeps the original gate and budgets.

The following obligations would be needed to turn a revised prototype into a
Lean checker.

1. Prove the positivity and domain checks on the full stage boxes and reuse
   the E1E outward square-root and pressure-margin arguments. Prove the
   branch derivative or slope bounds for both nonsmooth speed operations,
   including zero and ties. Relate the assembled stencil to the pinned
   exact-real Euler step. If covering one- and two-cell grids, account for
   aliased stencil columns before taking row bounds.
2. Prove the componentwise centered enclosure and outward endpoint
   arithmetic. Lift the result through every SSPRK3 stage and both exact
   blends. If an enclosure changes coordinates, prove both coordinate
   maps and the conversion back to conserved-component widths. For the
   affine contact route, prove exact input recognition, invariance of all
   FE and SSPRK3 stages, equality with the scalar flux update, soundness
   of the scalar CFL and row-sum guards, and projection to all components.
3. If retaining restart, prove the norm bound on each box, stage-domain
   retention for both exact inputs, the checked local word defect, and the
   prefix induction. Return a component enclosure and check both budgets.
4. Reuse E1E's decoded-parameter and successor-word binding, rejection order
   and admissibility premises. Replay FE and SSPRK3 with the compiled
   driver, include negative controls for margins, branches, words and
   both budgets, and measure the production fixture under the fixed gate.
   Set resource limits that admit and bound a 1,000-step trace.

A future contract should bind the accepted E1E scope and baseline revision, the
real and binary64 FE/SSPRK3 dispatch and refinements, the interval and decoding
modules and their proofs, the case and trace provenance sources, the Lean and
Mathlib toolchain, and the Float model and square-root source. Pin the new checker,
oracle and imported oracle hashes, the fixed fixture inputs and actual timestep
words, and replay commands, runner, binaries and evidence hashes. Keep the
accepted E1E pins intact. [E1E pin inventory](../specifications/E1E-results.json)

## Replay

The original matrix comes from the GitHub-hosted replay of
`25f33225f5297890d48b7d87173403e85f70d78a`, using Python 3.14.4, Linux x86_64, and an
AMD EPYC 9V45 96-Core Processor. The study oracle SHA-256 is
`f7ae546a152fa95f4a1deb2be60fe5ad0d8f54f875c76560fd36ffdf1d206bff`. The run artifact
`e1w-study-replay` contains the exact prefix data, output tables,
oracle dependency hashes and self-check log. The commands below run the
same suite locally. The artifact digest reported by Actions is
`sha256:4a3a2235c049d4f0e96f27b4b66c00a6bbf92b7451bce0b2034596a6f06e7087`.
[Hosted replay](https://github.com/rois1995/CFD_Lean/actions/runs/47396846080/job/145264535790) ·
[Replay artifact](https://github.com/rois1995/CFD_Lean/actions/runs/47396846080/artifacts/15874726431)

The repository sine rows come from the hosted review replay at
`0b099b0205506e3c4c8eaf077fbaea1667ab83f3`, using Python 3.14.4, Linux x86_64, and an
Intel(R) Xeon(R) 6973P-C. The study oracle SHA-256 is
`cb13e4f04d1ccd44813026a79c2cd6ebda7a6c4fa289c6188a1806cb9a6cac20`. Actions reports artifact digest
`sha256:fd863b12608a94b05d7736f96aec59862da6111cc35034dd3e246d968bcf6ba3`.
[Hosted review replay](https://github.com/rois1995/CFD_Lean/actions/runs/47400771546/job/145278284769) · [Review replay artifact](https://github.com/rois1995/CFD_Lean/actions/runs/47400771546/artifacts/15878086744)

```sh
git rev-parse HEAD
python3 --version
python3 benchmarks/ReviewCases/e1w_study_oracle.py check
python3 benchmarks/ReviewCases/e1w_study_oracle.py burgers --details burgers.jsonl
python3 benchmarks/ReviewCases/e1w_study_oracle.py contact --details contact.jsonl
python3 benchmarks/ReviewCases/e1w_study_oracle.py euler --details euler.jsonl
```

[Archived workflow commands](https://github.com/rois1995/CFD_Lean/blob/d71f4cb950ea04fa178087ac6481e6473d2d7167/.github/workflows/e1w-study.yml) reproduce the hosted inputs and invocation.
