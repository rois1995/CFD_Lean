# E1W-E Euler stability in a characteristic basis

**The 192-bit shadow with characteristic restart is the first technique
in the E1W studies to certify 1,000 FE and SSPRK3 steps on the
off-family repository Euler density wave.** The binary64 error bounds
are about `4.53e-15` for FE and `1.94e-13` for SSPRK3, both below
`2^-38`. The shadow checker uses the full Euler stencil on these
decoded inputs. The GitHub-hosted checker took 18.536 s for FE and
46.399 s for SSPRK3. Both met the 60 s checker-time gate on that runner.

The direct binary64 characteristic restart reached 55 FE and 50 SSPRK3
steps at CFL 0.5. Its measured factor was `1 + C·dt`, with peak `C`
about 37–38 across CFL 0.5 and 0.1. The shadow certificate shows that
the direct restart's early cutoff came from its propagated bound on
these trajectories.

## Inputs and comparison

The base is `1be86f2990fa3a67151d2ad77ea1f92a7389c0c6` on
`develop`, the merge of E1W. The smooth case uses E1W's
`reference-wave` initializer for the repository sine benchmark, with binary64
evaluation of the cell averages at N=64. The shock case is the E1E periodic
shock tube at N=16 and N=64. Each run holds the initial planned timestep
fixed. The real trajectory starts from the same decoded binary64 initial
words as the machine replay and uses the same decoded `dt`, `dx`, and
`gamma`. SSPRK3 uses exact rational blend weights on the real trajectory.
The error metric is the maximum absolute discrepancy across all conserved
components and cells. It measures arithmetic error of the discrete
trajectory with these inputs. [E1W study](E1W-study.md) ·
[Density-wave fixture](../benchmarks/fv1d/euler-density-wave.json) ·
[E1E Python replay](../benchmarks/ReviewCases/e1e_euler_oracle.py) ·
[E1W-E Python oracle](../benchmarks/ReviewCases/e1w_euler_basis_oracle.py)

| Fixture | N | Planning CFL | Fixed timestep `dt` |
| --- | ---: | ---: | ---: |
| Density wave | 64 | 0.5 | 0.002048485645614549 |
| Density wave | 64 | 0.1 | 0.0004096971291229098 |
| Shock tube | 16 | 0.5 | 0.026411070460266143 |
| Shock tube | 64 | 0.5 | 0.006602767615066536 |

The baseline rows reuse E1W's naive interval step, centered enclosure (a)
and componentwise restart (c) at p=80. Each is rerun with the same
error-only gate as the characteristic checker. The 1.74 FE and 2.08 SSPRK3
restart bounds quoted in E1W belong to the separate dyadic contact fixture.
The comparison here uses E1W's general methods on the repository sine wave
and shock tube, with no affine contact projection.

## Characteristic restart

Let `w` be the decoded replay state and `q` the exact current state.
Propagate a scalar upper bound `r` on `||T⁻¹(q−w)||∞`. Each cell supplies
a 3×3 block in `T`. From that cell's center take rational approximations
`u` and `c` to velocity and sound speed. Use the usual conservative Euler
right eigenvector formulas at those frozen values, with
`H = u²/2 + c²/(gamma−1)`. The columns are
`(1,u−c,H−uc)`, `(1,u,u²/2)`, and `(1,u+c,H+uc)`.
The inverse uses `δp = (gamma−1)(δE−uδm+u²δρ/2)`.
Put `a = δp/c²` and `b = (δm−uδρ)/c`. The three amplitudes are
`((a−b)/2, δρ−a, (a+b)/2)`. The arithmetic encloses the same
exact rational basis and its inverse from these formulas.

At a restart from the previous basis `Told` to the current one `T`, the
radius is multiplied by a bound `B ≥ max(1, ||T⁻¹ Told||∞)`.
The basis stays fixed within the step, including every SSPRK3 stage.
For each FE stage, expand the point image enclosure by the incoming
characteristic radius converted to a conservative-component box using the
row sums of `|T|`. Audit density and pressure throughout this box against
E1E's `2^-24` margin. This covers the segments between the two input
trajectories for the mean-value bound.

The FE stencil calculation encloses each entry of `T⁻¹ J T`. It applies
the physical flux derivative to each input basis column and maps each
stencil column through the output cell's inverse. The physical flux
derivative cancels in the center block. The identity and the two
dissipation contributions to that block are combined before taking the
absolute row sum. The Rusanov speed keeps the winning derivative when one
endpoint strictly wins and includes both possibilities at a tie, with zero
for inactive sides. The absolute velocity derivative includes
`[-1,1]` where zero cannot be excluded. These enclosures cover
almost-everywhere derivatives along each input segment, including a
segment that stays on a tie.

Clamp the stage norm bounds `L₁, L₂, L₃` below by one. The step factor is
`L = B·L₁` for FE and
`L = B·[1/3 + (2/3)·L₃·(3/4 + (1/4)·L₂·L₁)]` for SSPRK3.
The local defect `d` is an upper bound on the characteristic norm of the
difference between the enclosed exact one-step image of `w` and the
decoded binary64 output. The new radius bounds `Lr + d` and the
conservative-component discrepancy is at most `||T||∞ r_new`.

All enclosures, changes of basis and budget comparisons use integer
arithmetic and exact rationals with outward rounding. The characteristic
checker stores endpoints as integers in units of `2^-192`, with integer
square roots and exact conversion of the decoded inputs. Input generation,
machine replay and display use binary64. In the direct runs, the
binary64 successor is generated outside the checker and its words are
replayed inside, as in E1W.

## Measurements

The baseline table gives accepted steps followed by the growth measure
for each technique. Naive and (a) give the geometric mean width growth
from the first to the last measured step. Both restart techniques give
the range of certified step factors. Growth includes
the first error-budget rejection. In every row the first failing prefix
is the reported horizon plus one.

| Fixture | N | CFL | Method | Naive | Centered (a) | Restart (c) |
| --- | ---: | ---: | --- | ---: | ---: | ---: |
| Wave | 64 | 0.5 | FE | 19 / 4.534 | 96 / 1.350 | 12 / 2.036–2.054 |
| Wave | 64 | 0.5 | SSPRK3 | 10 / 16.739 | 80 / 1.401 | 8 / 2.768–2.804 |
| Wave | 64 | 0.1 | FE | 54 / 1.717 | 408 / 1.074 | 42 / 1.208–1.211 |
| Wave | 64 | 0.1 | SSPRK3 | 40 / 2.000 | 378 / 1.075 | 33 / 1.232–1.235 |
| Shock | 16 | 0.5 | FE | 20 / 4.290 | 60 / 1.617 | 8 / 3.200–4.105 |
| Shock | 16 | 0.5 | SSPRK3 | 9 / 18.404 | 46 / 1.788 | 4 / 10.324–16.158 |
| Shock | 64 | 0.5 | FE | 18 / 5.257 | 52 / 1.747 | 8 / 3.200–4.233 |
| Shock | 64 | 0.5 | SSPRK3 | 9 / 22.142 | 37 / 2.073 | 4 / 11.966–16.158 |

| Fixture | N | CFL | Method | Accepted | Peak accepted error | First rejected error | L | Initial (L−1)/dt | Peak (L−1)/dt | Checker s |
| --- | ---: | ---: | --- | ---: | ---: | ---: | --- | ---: | ---: | ---: |
| Wave | 64 | 0.5 | FE | 55 | 3.609e-12 | 3.854e-12 | 1.052633–1.076377 | 25.69 | 37.28 | 2.574 |
| Wave | 64 | 0.5 | SSPRK3 | 50 | 3.544e-12 | 3.788e-12 | 1.054023–1.077875 | 26.37 | 38.02 | 5.772 |
| Wave | 64 | 0.1 | FE | 175 | 3.623e-12 | 3.676e-12 | 1.010527–1.015101 | 25.69 | 36.86 | 8.998 |
| Wave | 64 | 0.1 | SSPRK3 | 141 | 3.615e-12 | 3.674e-12 | 1.010582–1.015160 | 25.83 | 37.00 | 16.803 |
| Shock | 16 | 0.5 | FE | 11 | 3.174e-12 | 4.635e-12 | 1.459957–3.059389 | 36.17 | 77.97 | 0.127 |
| Shock | 16 | 0.5 | SSPRK3 | 10 | 3.21e-12 | 4.896e-12 | 1.516503–2.668528 | 51.82 | 63.18 | 0.296 |
| Shock | 64 | 0.5 | FE | 10 | 2.177e-12 | 4.922e-12 | 1.955357–3.012200 | 144.69 | 304.75 | 0.440 |
| Shock | 64 | 0.5 | SSPRK3 | 14 | 3.441e-12 | 5.336e-12 | 1.539438–2.368627 | 207.28 | 207.28 | 1.745 |

On the density wave, reducing the timestep by five reduces the peak
`L−1` by about five. The first-step and peak rates both agree closely
across the two CFL values for each method. This comparison holds at fixed
N=64. In particular, even the componentwise FE (c) bound has a nearly
constant `(L−1)/dt` at fixed N across these CFLs, about 515. The
characteristic metric reduces the measured coefficient by roughly an
order of magnitude. It extends the restart horizon on every row. The
centered enclosure (a) still accepts the most steps across this matrix.
The observed factors give cumulative growth at most `exp(38.02 T)`
over the measured smooth prefixes. That rate still leaves room for
substantial overestimation in a worst-case recurrence.
Repeating the binary64 characteristic runs at p=80 for the CFL 0.5 wave
gave the same horizons and displayed bounds.
On the periodic shock tube the large spatial jumps and changes of frame
lead to much larger bounds and horizons of 10–14 steps.

### High-precision shadow certificate

Generate each new high-precision shadow state by rounding the midpoint
of an enclosed exact one-step image onto the dyadic grid. The checker
recomputes the interval image and encloses the exact trajectory relative
to the supplied shadow state using the same characteristic restart.
Its local defects are bounded by the difference between the exact image
and the rounded shadow. No affine contact assumption is needed.

At each prefix, the exact rational distance between the decoded binary64
state and the shadow, plus the certified shadow error in conserved
coordinates, bounds the binary64 error by the triangle inequality.
The checker also replays the binary64 successor words. The timed
checker includes both checks, the rational distance, and the budget
comparison. Generation of both successor states is timed separately.
All shadow rows use p=192 and CFL 0.5.

| Fixture | N | CFL | Method | Accepted | Stop | Peak shadow error | Peak distance | Peak certificate | Checker s | Generation s |
| --- | ---: | ---: | --- | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| Wave | 64 | 0.5 | FE | 1000 | step-limit | 4.717972e-42 | 4.522711e-15 | 4.522711e-15 | 18.536 | 2.279 |
| Wave | 64 | 0.5 | SSPRK3 | 1000 | step-limit | 1.226469e-42 | 1.934391e-13 | 1.934391e-13 | 46.399 | 6.452 |
| Shock | 16 | 0.5 | FE | 1000 | step-limit | 1.807716e-46 | 9.669074e-16 | 9.669074e-16 | 4.737 | 0.596 |
| Shock | 16 | 0.5 | SSPRK3 | 1000 | step-limit | 2.186039e-49 | 6.001358e-14 | 6.001358e-14 | 11.514 | 1.650 |
| Shock | 64 | 0.5 | FE | 530 | error-budget | 3.553556e-12 | 1.315144e-15 | 3.553999e-12 | 9.611 | 1.191 |
| Shock | 64 | 0.5 | SSPRK3 | 1000 | step-limit | 1.764277e-23 | 7.569727e-14 | 7.569727e-14 | 45.475 | 6.373 |

Peak errors are over accepted prefixes. The 64-cell shock FE row
stopped at its next step because the shadow radius exhausted the
error budget. The peak binary64-to-shadow distance remained
small over its accepted prefix.

The earlier local run on Python 3.12.3 and an Intel Core i7-9700 measured
49.6 s for FE and 127.8 s for SSPRK3 on the wave, including trajectory
generation with the shared point-image calculation. The independent
reviewer replayed those commands in 21.9 s and 52.8 s respectively,
also including generation. The hosted replay uses the separate timers
defined above.

### Precision cost

Suppose the checked restart factors are bounded by `1+C·dt`, the
per-step shadow defect including radius rounding is at most `D·2^-p`
in characteristic coordinates, and the norm conversion to conserved
variables is bounded by `M`. With initial radius zero, the shadow
error at step `k` is bounded by
`M D 2^-p Σⱼ₌₀ᵏ⁻¹ (1+C·dt)ʲ ≤ M D k 2^-p exp(C T)`,
where `T = k·dt`. For shadow error allocation `b`, a sufficient
planning estimate is

```text
p ≥ C T / ln(2) + log₂(1/b) + log₂(M D k).
```

When `C·dt > 0`, the geometric sum gives a tighter estimate.
Products of individual checked factors can account for growth
concentrated in part of the run. Allocate `b` from the budget after
reserving room for the binary64-to-shadow distance. For example, using
`C ≈ 38` and `T ≈ 2.05` gives a growth allowance near `exp(78)`
and adds about 112 bits before the budget, conversion and defect factors. This extrapolates the measured
short-prefix rate and shows why high precision can absorb a compounding
factor. A candidate precision picked this way still has to pass the
stage domain checks and final budget. The checked factors and defect
bounds can depend on that precision.

## Recommendation

Carry the shadow plus characteristic restart forward as a candidate for
long-horizon Euler arithmetic certification. It applies to the full
Euler state and meets the wave gate on the hosted runner. Keep
centered full-box (a) available for short cases and as a fallback.
The 192-bit FE cutoff on the 64-cell shock leaves the choice of a
general mode open. Test per-run precision on that case and confirm
both the horizon and checker time before choosing a default.

## Replay

The baseline and direct-restart timings are the original local
measurements on Python 3.12.3 and an Intel Core i7-9700. They include
replay and enclosure checks through the first failing prefix. The
shadow timing and platform are recorded by the path-filtered hosted
workflow, including the executing head and the oracle hashes.
[Hosted workflow](../.github/workflows/e1w-e-study.yml)

The hosted replay used `dcf677d4c50392648905a2a3f83c722dbb22ea8a` with
Python 3.14.4 on Linux x86_64, AMD EPYC 9V45 96-Core Processor. The replay
artifact digest is `sha256:45f8d6d7a61bbfa6a11213f3a019842914f5afeb0d87325ce9d282d5a6d980e3`.
[Hosted replay](https://github.com/rois1995/CFD_Lean/actions/runs/47408874194/job/145306721740) ·
[Replay artifact](https://github.com/rois1995/CFD_Lean/actions/runs/47408874194/artifacts/15881227310)

```sh
export PYTHONDONTWRITEBYTECODE=1
oracle=benchmarks/ReviewCases/e1w_euler_basis_oracle.py
python3 "$oracle" check
for fixture in 'reference-wave 64 0.5' 'reference-wave 64 0.1' 'shock 16 0.5' 'shock 64 0.5'; do
  for method in fe ssprk3; do
    for technique in naive a c characteristic; do
      python3 "$oracle" $fixture "$method" "$technique"
    done
  done
done
for fixture in 'reference-wave 64' 'shock 16' 'shock 64'; do
  read -r name n <<< "$fixture"
  for method in fe ssprk3; do
    python3 "$oracle" "$name" "$n" 0.5 "$method" shadow
  done
done
```
