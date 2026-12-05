# E1W-E proposed Euler shadow trajectory certificate

**Proposed for independent freeze.** E1W-E covers a posteriori
arithmetic error for first-order Rusanov on the uniform periodic 1D Euler
grid, with Forward Euler (FE) or SSPRK3. It uses E1E's exact-real
discrete trajectory at decoded inputs. The high-precision shadow is
an auxiliary trajectory and has its own certified error bound.
[E1E contract](E1E-euler-proposal.md) ·
[E1W-E study](../references/E1W-E-study.md) ·
[Result and pin map](E1W-E-results.json)

## Claim and input binding

Let `w₀` be the supplied binary64 initial words and `wₖ` the supplied
successor words. Let `q₀ = decode(w₀)` and
`qₖ = E1E.eulerExact(method, dx, gamma, dtₖ, qₖ₋₁)` using the decoded
width, gamma, and each actual recorded timestep. For every accepted
prefix `k` including zero, the checker returns an array of nonnegative
rational bounds `bₖ[i,j]` in cell-major order with density, momentum
density, and total energy density in each cell. It proves

```text
|decode(wₖ)[i,j] − qₖ[i,j]| ≤ bₖ[i,j] ≤ 2^-38
```

for every cell and component. For an accepted nonzero prefix, the
observed successor is bitwise equal to the pinned binary64 transition
of the preceding observed state. Establish bound and shape at each
prefix. A successful call returns the complete prefix report. A rejected
call returns its first failure and prefix. A preceding prefix can
be certified by truncating the supplied trace at that prefix.
Discrepancy is the sole budget test. The result represents arithmetic
error in this specific discrete trajectory.

Reuse E1E's finite-word decoding, exact parameter binding, native
first-order FE and SSPRK3 dispatch and coefficient pins, and real
Shu–Osher blend weights. Bind `dx`, `gamma`, `cfl`, and `cfl_max`
with `dx ≥ 2^-24`, `gamma > 1`, and `0 < cfl ≤ cfl_max`; each
decoded timestep is nonnegative. The actual recorded timesteps enter
the maps. Planning CFL binds configuration and the qualification
fixtures. The discrepancy theorem uses the checked local factors
without a CFL stability premise. The native execution and square-root
model assumptions are inherited from E1E. A replay bound is relative
to the supplied initial words and timesteps.

Setup follows E1E's order. Check initial component shape and cell
count, native coefficient pins, decoded parameters, trace count,
precision and resource limits, then initial word decoding. The error budget is
fixed and therefore valid by construction. At each step first decode
and validate the timestep, check the successor shape and decode its
words, and check successor-word binding. Then construct and audit
the shadow enclosure, check the result shape, and test the maximum
component discrepancy. Retain the E1E failure classes and prefix
numbers, with `invalid-parameters` for failed margins or square-root
audits and no width-budget test. Failures are absorbing. Initialize
the prefix-zero result with zero bounds after setup succeeds.
[E1E checker](../CFDLean/Exec/E1/EulerIntervalTrajectory.lean) ·
[E1E generic rejection order](../CFDLean/Exec/E1/IntervalTrajectory.lean)

## Shadow restart

Set `s₀ = q₀` exactly. At step `k` freeze a cellwise characteristic
basis `Tₖ` from the lower dyadic endpoints of the enclosed velocity
and sound speed at `sₖ₋₁`, with its analytic inverse at those same
rational values. For frozen velocity `u` and positive sound speed
`c`, set `H = c²/(gamma−1) + u²/2`. The columns are
`(1,u−c,H−uc)`, `(1,u,u²/2)`, and `(1,u+c,H+uc)`.
Use the same basis for all FE stages and exact blends of this step.
Outwardly enclose the basis, inverse, and matrix products.

The previous certificate bounds the characteristic residual by
`rₖ₋₁`. Use a bound `Bₖ ≥ max(1, ‖Tₖ⁻¹Tₖ₋₁‖∞)` for the
change of basis, with `B₁ = 1`. Build a conservative component tube
using the row sums of `|Tₖ|` applied to the incoming characteristic
radius. At each FE input audit the entire tube with the E1E density
and pressure floor `2^-24` and the checked outward square root.
The tube covers the segment joining both inputs to the FE map.
Certified row sums of the interval stencil in characteristic
coordinates give factors `L₁,L₂,L₃ ≥ 1`; FE uses only `L₁).
Include zero and ties in the speed-derivative enclosures and check
the guards on every stage tube before consuming its result.

Use the same stage interval computations to enclose the exact step
from the shadow point. For SSPRK3, propagate the first and second
Euler differences, the `3/4,1/4` blend difference, and the final FE
stage and `1/3,2/3` blend. The combined comparison factor is

```text
Aₖ = Bₖ L₁                                           (FE)
Aₖ = Bₖ [1/3 + (2/3)L₃(3/4 + (1/4)L₂L₁)]           (SSPRK3).
```

Choose `sₖ` as the componentwise midpoint of the enclosed exact
step at `sₖ₋₁`, rounded down to the `2^-p` grid. For an interval
stored as grid numerators `[l,h]`, this is
`floor((l+h)/2)·2^-p`. Compute `dₖ` as an outward interval bound
on the characteristic norm of the difference from that midpoint.
Use `rₖ = round_up_p(Aₖ rₖ₋₁ + dₖ)`. For each conservative
component, use the corresponding absolute row sum bound
`Mₖ[i,j]` of the basis, then return

```text
bₖ[i,j] = |decode(wₖ)[i,j] − sₖ[i,j]| + Mₖ[i,j] rₖ.
```

The first term and final budget comparison are exact rational
operations. The recurrence follows the E1W-B restart induction
and local-defect decomposition where applicable. E1W-E supplies
its own Euler norm comparison, basis changes and stage tubes.
[E1W-B contract](E1W-B-proposal.md)

## Precision and resource limits

Use one integer precision `64 ≤ p ≤ 512` for the whole certificate.
Allow `3 ≤ N ≤ 1024`, `1 ≤ K ≤ 2048`, and
`3·N·K ≤ 262144`. A returned prefix component array has exactly
`3·N` entries. The trace and result retain at most the specified
component-step count plus the initial state. Cap every dyadic
endpoint magnitude at `2^1024` before using it in a subsequent
operation. Retain E1E's outward division and squared-endpoint
checks. With the endpoint cap and `p ≤ 512`, scaled radicands
before integer square root are bounded by `2^2048`. Record
`p` and these limits in the replay manifest with the inputs,
first failure or acceptance, and per-prefix component bounds.

Run tooling selects `p` from the target `K` and a confirmed
growth measurement. Use a seed's growth only after it accepts
the horizon and error tests at that precision. A candidate
estimate is `ceil(Kg + 38 + 16)`, where `g` is the measured
effective bits per step from a passing pilot and the last
term is empirical headroom. The tooling may use the recorded
fixed precisions for the qualification fixtures. The checker
verifies the supplied precision and every enclosure. Its soundness
depends on the checks independently of how the precision was
selected. A too-low precision may cause a rejection. A changing
precision grid is a follow-up.

## Proof obligations

1. Prove packed-coordinate correspondence, decode and coefficient
   binding, and first-order real and binary64 dispatch alignment
   using E1E. Keep rejection precedence and prefix numbering
   observable and prove that failure in an earlier check stops
   later arithmetic.
2. Prove outward rounding and checked square-root inclusion on the
   permitted grids, endpoint capping, positive density and pressure
   on each stage tube, and safe division. Prove Euler flux and speed
   bounds on the full segments, covering `abs` at zero and the
   Rusanov maximum on ties. The periodic stencil uses three distinct
   columns because `N ≥ 3`.
3. Prove the analytic basis and inverse identities, change-of-basis
   bound, characteristic stencil norm inequality, and conservative
   row-sum projection. Prove the enclosure of both FE inputs in
   each stage tube and the displayed SSPRK3 composition through
   the two exact blends.
4. Prove the enclosure of the point step, the midpoint defect
   bound, and the rounded restart induction for the exact-real
   trajectory at every accepted prefix. Use the triangle inequality
   for the per-component result, then prove error-only acceptance
   and faithful first failure.
5. Demonstrate exact arithmetic and word-binding controls, including
   speed zero and ties, incorrect words, failed margins, resource
   limits and error-budget rejection. Replay the fixed gate with
   the compiled checker and retain source, executable, trace and
   result provenance.
[E1W prospective proof work](../references/E1W-study.md#recommendation-and-prospective-proof-work)

## Qualification gate and pins

Run a standalone **compiled Lean checker** on a GitHub-hosted Linux
x86_64 runner. Run the four timed accepts sequentially in one job.
The study's passing timing reference is the Xeon 6975P-C. Record
the runner and CPU model for each observation. The gate is
`checker wall time < 60 s` per accept, including binding, audited
shadow construction, all checks and the certified reports. Time
trace generation and preparation separately. The checker time
excludes compilation and external artifact upload. Python runs
supply numerical controls only.

All rows use the pinned ordered initial words and fixed decoded
timestep for 1,000 steps, `N=64`, planning CFL `0.5`, and error
budget `2^-38`. Fixture definitions and executable settings are
recorded in the result map. Its native trace digest hashes, in
prefix order, the big-endian timestep word followed by all
cell-major successor words. The 192-bit control uses the same
shock FE native trace as the corresponding accepting row.

| Fixture | Method | Precision bits | Required outcome |
| --- | --- | ---: | --- |
| Repository sine density wave | FE | 105 | Accept all 1,000 steps and meet time gate |
| Repository sine density wave | SSPRK3 | 103 | Accept all 1,000 steps and meet time gate |
| E1E periodic shock tube | FE | 222 | Accept all 1,000 steps and meet time gate |
| E1E periodic shock tube | SSPRK3 | 167 | Accept all 1,000 steps and meet time gate |
| E1E periodic shock tube | FE | 192 | Reject with `error-budget` at the pinned oracle prefix |

The result map pins the E1E accepted contract and implementation,
E1W-B contract and implementation, the E1W study and Euler basis
oracle, the dependencies of the proposal oracle, the numerical
sources, and the Lean, Mathlib and Float model identities. Preserve
the E1E, E1W-B and interval baselines byte for byte. Implement the
checker, proof and replay in new modules. At independent freeze
record the proposal commit and accepted pins. Before implementation
acceptance, pin the new modules, the exact checker command, its
binary, the complete binary64 trace and the hosted outputs with
run and job provenance. The fixed gate remains pending until
compiled evidence is available.

MUSCL Euler, other reconstructions and integrators, 2D, and
`fv1d` or case-file integration are out of scope and may be
specified as separate follow-ups.

## Proposal replay

```sh
python3 benchmarks/ReviewCases/e1w_e_shadow_oracle.py check
python3 benchmarks/ReviewCases/e1w_e_shadow_oracle.py gate
```

The oracle derives the fixed-grid characteristic arithmetic from
the E1W-E study. Its short controls include a periodic alternating
density pair `1,4` at velocity zero and pressure `1/2`. At decoded
`gamma=2`, `dx=1`, and `dt=1/4`, FE gives alternating densities
`7/4,13/4` with unchanged momentum and energy and zero reported
component error. A stationary tie control exercises both methods.
Malformed traces check timestep-before-shape precedence, signed-zero
word binding, the full-tube density floor, and the precision cap.
The four word-pinned positive rows passed the proposal oracle. The
192-bit shock FE control rejected with `error-budget` at prefix 531.
Compiled result bindings remain open for independent freeze and
later implementation.
[Proposal oracle](../benchmarks/ReviewCases/e1w_e_shadow_oracle.py)
