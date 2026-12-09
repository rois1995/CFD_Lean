# E1W-E Euler stability in a characteristic basis

**All four cases met the error and horizon requirements on both
dedicated runners. The Python oracle met the fixed wall-time gate on
the Xeon 6975P-C.** SSPRK3 took 44.769 s on the wave and 51.571 s on
the shock on that runner. On the EPYC 7763, SSPRK3 took 71.065 s and
81.054 s respectively. The first passing grid for N=64 shock FE was
210 bits. The 192-bit control accepted 530 steps.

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

The pressure-perturbed wave keeps the benchmark density and velocity.
It uses cell averages of pressure `1 + 0.02 cos(2πx)` at N=64 and
recomputes the fixed timestep from that initial state.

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
checker stores endpoints as integers in units of `2^-p`, with integer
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
The fixed gate is 1,000 accepted steps at CFL 0.5 with a binary64
error budget of `2^-38` and total wall time below 60 seconds for
both methods on the N=64 repository wave and N=64 shock tube. The
timed vehicle for this study is the Python oracle. Wall time includes
successor generation and checking. The artifacts report
both components separately and include the stop reason for every run.

The effective growth is `log₂(E_peak / E₁) / (A−1)` bits per step
for `A > 1` accepted steps. Here `E₁` is the first shadow enclosure
error in conserved coordinates, and `E_peak` is the peak over accepted
prefixes. The rate includes new defects and conversion from the
characteristic norm. Peak certificate and shadow columns likewise
cover accepted prefixes.

#### Fixed 192-bit control

| Fixture | N | Method | Accepted | Peak binary64 bound | Peak shadow error | Bits/step | Checker s | Wall s |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Wave | 64 | FE | 1000 | 4.522711e-15 | 4.717972e-42 | 0.048791 | 19.089 | 21.638 |
| Wave | 64 | SSPRK3 | 1000 | 1.934391e-13 | 1.226469e-42 | 0.044410 | 72.861 | 83.732 |
| Pressure wave | 64 | FE | 1000 | 4.802885e-15 | 5.121264e-42 | 0.048909 | 19.112 | 21.672 |
| Pressure wave | 64 | SSPRK3 | 1000 | 1.976017e-13 | 1.317905e-42 | 0.044568 | 41.709 | 48.149 |
| Shock | 16 | FE | 1000 | 9.669074e-16 | 1.807716e-46 | 0.036274 | 5.424 | 6.168 |
| Shock | 16 | SSPRK3 | 1000 | 6.001358e-14 | 2.186039e-49 | 0.023870 | 18.439 | 21.260 |
| Shock | 64 | FE | 530 | 3.553999e-12 | 3.553556e-12 | 0.283854 | 8.540 | 9.707 |
| Shock | 64 | SSPRK3 | 1000 | 7.569727e-14 | 1.764277e-23 | 0.110017 | 60.726 | 69.905 |

#### Sizing and qualification runs

The oracle records 192 bits for every fixture and searches 64, 96, 128,
192, 256, 384, and 512 bits up to the first passing grid. It bisects the
passing and failing bracket to adjacent integers. These are empirical
thresholds from that search. The 64-bit search floor and the potential
for nonmonotone results limit any claim of a global minimum.
The model column is `ceil(Kg + 38 + 16)`, using the effective growth
`g` measured at the indicated passing pilot precision and a 16-bit
allowance for defects, accumulation, and conversion. Confirm that a
seed precision passes the horizon and error tests before using its
measured `g` to size another run.

On N=64 shock FE, the 192-bit run averaged 0.284 bits per step through
its 530 accepted steps, while the 210-bit run averaged 0.168 through
1,000. A wider propagated enclosure can loosen the mean-value bounds
on the restart factors, amplifying later radii at low precision. The
two rates also average over different horizons.

| Fixture | N | Method | Lower bracket | First passing p | Pilot p | Model p | Peak binary64 bound | Peak shadow error | Bits/step | Checker s | Wall s |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Wave | 64 | FE | 92 (953 steps) | 93 | 192 | 103 | 3.017602e-12 | 3.015511e-12 | 0.048803 | 15.919 | 18.031 |
| Wave | 64 | SSPRK3 | 90 (927 steps) | 91 | 192 | 99 | 3.338487e-12 | 3.145048e-12 | 0.044274 | 62.647 | 72.102 |
| Pressure wave | 64 | FE | 92 (948 steps) | 93 | 192 | 103 | 3.248076e-12 | 3.245987e-12 | 0.048909 | 16.022 | 18.160 |
| Pressure wave | 64 | SSPRK3 | 90 (919 steps) | 91 | 192 | 99 | 3.536629e-12 | 3.339028e-12 | 0.044409 | 35.769 | 41.377 |
| Shock | 16 | FE | 78 (244 steps) | 79 | 192 | 91 | 2.096231e-12 | 2.095264e-12 | 0.036433 | 4.423 | 5.045 |
| Shock | 16 | SSPRK3 | 68 (90 steps) | 69 | 192 | 78 | 2.582475e-12 | 2.522474e-12 | 0.023688 | 15.230 | 17.620 |
| Shock | 64 | FE | 209 (970 steps) | 210 | 210 | 222 | 2.757946e-12 | 2.756874e-12 | 0.167961 | 17.049 | 19.359 |
| Shock | 64 | SSPRK3 | 154 (940 steps) | 155 | 192 | 165 | 2.451502e-12 | 2.375805e-12 | 0.110229 | 57.621 | 66.265 |

The model estimates are 8–12 bits above the first passing grid in
this matrix. The full matrix also repeats each passing threshold
with an extra 12 bits to check a fixed per-case policy. Every case
passes the error and horizon tests at that precision. The matrix
N=64 SSPRK3 wave and shock runs exceed 60 s wall on their individual
runner assignments, at 71.058 s and 65.779 s respectively. Use the
dedicated jobs for comparisons across fixtures and methods within one
runner. Matrix rows have per-job CPU provenance in their artifacts.

| Fixture | N | Method | Fixed p | Accepted | Peak binary64 bound | Peak shadow error | Bits/step | Checker s | Wall s |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Wave | 64 | FE | 105 | 1000 | 4.522711e-15 | 7.362088e-16 | 0.048803 | 15.777 | 17.881 |
| Wave | 64 | SSPRK3 | 103 | 1000 | 1.942054e-13 | 7.662904e-16 | 0.044320 | 61.632 | 71.058 |
| Pressure wave | 64 | FE | 105 | 1000 | 4.821933e-15 | 7.924773e-16 | 0.048909 | 15.910 | 18.041 |
| Pressure wave | 64 | SSPRK3 | 103 | 1000 | 1.984158e-13 | 8.140531e-16 | 0.044510 | 35.640 | 41.214 |
| Shock | 16 | FE | 91 | 1000 | 1.480939e-15 | 5.140316e-16 | 0.036440 | 4.614 | 5.256 |
| Shock | 16 | SSPRK3 | 81 | 1000 | 6.06592e-14 | 6.456156e-16 | 0.023669 | 15.403 | 17.822 |
| Shock | 64 | FE | 222 | 1000 | 2.030365e-15 | 6.986306e-16 | 0.168014 | 17.072 | 19.387 |
| Shock | 64 | SSPRK3 | 167 | 1000 | 7.629738e-14 | 6.001128e-16 | 0.110037 | 57.128 | 65.779 |

The four fixed-precision cases also ran sequentially in one hosted job
on Python 3.14.4, Linux x86_64, AMD EPYC 7763 64-Core Processor.
The job executed `b3fee5c7f0b9f4f87cfc14a7dba8b9305ab735c9` with the same oracle and input
hashes as the full matrix.

| Fixture | Method | Fixed p | Accepted | Peak binary64 bound | Peak shadow error | Bits/step | Checker s | Generation s | Wall s |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Wave | FE | 105 | 1000 | 4.522711e-15 | 7.362088e-16 | 0.048803 | 25.198 | 3.370 | 28.586 |
| Wave | SSPRK3 | 103 | 1000 | 1.942054e-13 | 7.662904e-16 | 0.044320 | 61.587 | 9.458 | 71.065 |
| Shock | FE | 222 | 1000 | 2.030365e-15 | 6.986306e-16 | 0.168014 | 30.976 | 4.022 | 35.018 |
| Shock | SSPRK3 | 167 | 1000 | 7.629738e-14 | 6.001128e-16 | 0.110037 | 70.466 | 10.564 | 81.054 |

Artifact digest `sha256:6c762bdc60c9e029fa197f8daeab9ca8be4b68d5031398d97711dad5084e1e5b`.
[Dedicated gate job](https://github.com/rois1995/CFD_Lean/actions/runs/47541247895/job/145739779659) · [Gate artifact](https://github.com/rois1995/CFD_Lean/actions/runs/47541247895/artifacts/15941397888)


The same four cases ran sequentially again at
`e63d7fe98ed070d21f0e55e29553f8008f9100ff` on Python 3.14.4,
Linux x86_64, Intel Xeon 6975P-C, with matching oracle and input hashes.
All four accepted 1,000 steps under the same error budget. The peak
bounds matched the EPYC rows above at the reported precision.

| Fixture | Method | Fixed p | Checker s | Generation s | Wall s |
| --- | --- | --- | --- | --- | --- |
| Wave | FE | 105 | 15.830 | 2.106 | 17.946 |
| Wave | SSPRK3 | 103 | 38.844 | 5.914 | 44.769 |
| Shock | FE | 222 | 20.368 | 2.679 | 23.058 |
| Shock | SSPRK3 | 167 | 44.841 | 6.718 | 51.571 |

Artifact digest `sha256:dc7812944fe5bbbcf39484d1f21b7417d4de3fff97d897b5da5805713bd13245`.
[Xeon gate job](https://github.com/rois1995/CFD_Lean/actions/runs/47541696041/job/145741249781) ·
[Xeon gate artifact](https://github.com/rois1995/CFD_Lean/actions/runs/47541696041/artifacts/15942245401)

#### Decreasing precision

The schedule uses `p_j = min(p_start, p_floor + ceil((K−j)g))` with
`g` from the passing high-precision pilot. The starting precision
is the measured threshold plus 12 bits. The floor is the larger of
64 and `p_start − ceil((K−1)g)`. When precision changes, the checker
rounds the previous basis intervals outward onto the new grid and
keeps the propagated radius as an exact rational. It encloses the
earlier shadow state on the new grid and rechecks the local defect
at the new precision. It applies the same error test at every step.

| Fixture | N | Method | Precision | Accepted | Peak binary64 bound | Peak shadow error | Bits/step | Checker s | Wall s | Wall saved |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Wave | 64 | FE | 105–64 | 1000 | 4.522711e-15 | 8.570566e-16 | 0.049023 | 15.509 | 17.588 | 1.64% |
| Wave | 64 | SSPRK3 | 103–64 | 1000 | 1.947202e-13 | 1.28144e-15 | 0.045063 | 60.628 | 69.871 | 1.67% |
| Pressure wave | 64 | FE | 105–64 | 1000 | 4.821954e-15 | 9.154337e-16 | 0.049117 | 15.621 | 17.720 | 1.78% |
| Pressure wave | 64 | SSPRK3 | 103–64 | 1000 | 1.989182e-13 | 1.316912e-15 | 0.045205 | 34.662 | 40.099 | 2.71% |
| Shock | 16 | FE | 91–64 | 1000 | 1.498627e-15 | 5.676883e-16 | 0.036583 | 4.504 | 5.133 | 2.33% |
| Shock | 16 | SSPRK3 | 81–64 | 1000 | 6.073499e-14 | 8.76763e-16 | 0.024111 | 15.164 | 17.546 | 1.55% |
| Shock | 64 | FE | 222–64 | 1000 | 2.030386e-15 | 7.124182e-16 | 0.168043 | 15.085 | 17.164 | 11.46% |
| Shock | 64 | SSPRK3 | 167–64 | 1000 | 7.635754e-14 | 6.603854e-16 | 0.110175 | 52.954 | 60.981 | 7.29% |

All eight schedules reached 1,000 steps.
Median wall-time saving was 2.1% against fixed runs at the same
starting precision, with a range of 1.6% to 11.5%.
7 schedules reached the horizon faster than the smallest tested passing
fixed precision for their fixture. Times are single measurements.

#### FE smooth-wave scaling

Every row uses p=192 and CFL 0.5. Each run generates and checks every
prefix up to its target `K`.

| N | K | Accepted | Peak binary64 bound | Peak shadow error | Bits/step | Checker s | Wall s |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 16 | 250 | 250 | 2.303466e-15 | 3.298175e-52 | 0.061606 | 1.859 | 2.112 |
| 16 | 500 | 500 | 2.95111e-15 | 3.341781e-52 | 0.030779 | 3.703 | 4.205 |
| 16 | 1000 | 1000 | 3.238524e-15 | 3.394433e-52 | 0.015397 | 7.441 | 8.451 |
| 16 | 2000 | 2000 | 3.569273e-15 | 3.492121e-52 | 0.007715 | 14.803 | 16.798 |
| 64 | 250 | 250 | 3.30549e-15 | 1.981952e-49 | 0.097339 | 4.762 | 5.404 |
| 64 | 500 | 500 | 4.522711e-15 | 8.948613e-46 | 0.072902 | 9.502 | 10.775 |
| 64 | 1000 | 1000 | 4.522711e-15 | 4.717972e-42 | 0.048791 | 18.983 | 21.527 |
| 64 | 2000 | 2000 | 4.522711e-15 | 5.692799e-40 | 0.027842 | 38.315 | 43.432 |
| 256 | 250 | 250 | 5.227429e-15 | 6.391004e-53 | 0.050756 | 29.064 | 32.854 |
| 256 | 500 | 500 | 7.105995e-15 | 4.988886e-51 | 0.037925 | 57.810 | 65.338 |
| 256 | 1000 | 1000 | 7.105995e-15 | 1.859877e-47 | 0.030820 | 115.406 | 130.480 |
| 256 | 2000 | 2000 | 9.760195e-15 | 4.959319e-41 | 0.026081 | 230.466 | 260.625 |

An eightfold increase in steps took 7.93–8.04×
as long across the three mesh sizes. At fixed K the 16-fold increase
in cells took 15.44–15.56× as long across the hosted jobs. These ratios are descriptive because
the matrix can assign different CPUs to different mesh sizes.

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

Keep this PR as a study. A future E1W-E proposal can use the Xeon
result as evidence that the route can meet the wall-time target.
Use a compiled Lean checker as the future contract's timing vehicle,
following E1W-B, and specify the qualification runner. The timing
measurements in this study are for Python oracles and are indicative
of compiled performance. Profile the three stage bounds and their
restart composition in each SSPRK3 step. For these fixtures, use fixed
per-case precision at the measured threshold plus 12 bits as the
starting policy. Keep decreasing precision experimental.


## Replay

The hosted matrix repeats the local E1W baseline and direct-restart
cases as well as the shadow, precision, and scaling studies. The
baseline and direct-restart tables above retain the original local
measurements on Python 3.12.3 and Intel Core i7-9700. The earlier hosted
192-bit replay is archived alongside the extended study.
[Archived workflow commands](https://github.com/rois1995/CFD_Lean/blob/d71f4cb950ea04fa178087ac6481e6473d2d7167/.github/workflows/e1w-e-study.yml) ·
[Earlier 192-bit replay](https://github.com/rois1995/CFD_Lean/actions/runs/47408874194/artifacts/15881227310)

The `ubuntu-latest` replay jobs executed commit
`2febdcb8ae29fd443980a35b30e6d044685e9363`. Each artifact
contains the exact runtime environment, input and oracle hashes,
control log, and individual attempt results. Runner environments:

- Python 3.14.4, Linux x86_64, AMD EPYC 7763 64-Core Processor
- Python 3.14.4, Linux x86_64, AMD EPYC 9V45 96-Core Processor
- Python 3.14.4, Linux x86_64, AMD EPYC 9V74 80-Core Processor
- Python 3.14.4, Linux x86_64, INTEL(R) XEON(R) PLATINUM 8573C
- Python 3.14.4, Linux x86_64, Intel(R) Xeon(R) 6975P-C

[Full hosted run and job list](https://github.com/rois1995/CFD_Lean/actions/runs/47426483800)

| Matrix artifact | SHA-256 digest |
| --- | --- |
| [baseline-reference-wave-64-0.1-both](https://github.com/rois1995/CFD_Lean/actions/runs/47426483800/artifacts/15891217969) | `sha256:df9fbcc7afcf0480c6f337b3e375b16c88895f8ca0eb6c8e525f0f291934486b` |
| [baseline-reference-wave-64-0.5-both](https://github.com/rois1995/CFD_Lean/actions/runs/47426483800/artifacts/15889474449) | `sha256:1d3e99760455c01a1191964f3d22f4bd5c65430da39fdf215014a0312c638613` |
| [baseline-shock-16-0.5-both](https://github.com/rois1995/CFD_Lean/actions/runs/47426483800/artifacts/15891970804) | `sha256:b3df058426cdea95ebc5e7b7071dcbcbd4fb2ddc02ecbf2b2d0e122fda7e7dad` |
| [baseline-shock-64-0.5-both](https://github.com/rois1995/CFD_Lean/actions/runs/47426483800/artifacts/15891040490) | `sha256:571d5642805f6ba4b60455edc32e41ec8d12150a294d6990a97b7248610770ca` |
| [qualify-perturbed-wave-64-0.5-fe](https://github.com/rois1995/CFD_Lean/actions/runs/47426483800/artifacts/15889534566) | `sha256:5ec8d8189429b7fee8a013d857a80026bc074c43a7b7596205365dc4fb7241b7` |
| [qualify-perturbed-wave-64-0.5-ssprk3](https://github.com/rois1995/CFD_Lean/actions/runs/47426483800/artifacts/15891117736) | `sha256:a0376f453c6d4416abad237806fb5fdf65cdc9496c47f34517047d8519debe25` |
| [qualify-reference-wave-64-0.5-fe](https://github.com/rois1995/CFD_Lean/actions/runs/47426483800/artifacts/15891007171) | `sha256:ffaedbf55e18528ce5b94ec18199a61ad70f82a0708d87a818ec93d41c98398d` |
| [qualify-reference-wave-64-0.5-ssprk3](https://github.com/rois1995/CFD_Lean/actions/runs/47426483800/artifacts/15892305739) | `sha256:73ceeb7379a484dea47a219eeca7e413a29d527e64e1bdd88d19fc77e5228b01` |
| [qualify-shock-16-0.5-fe](https://github.com/rois1995/CFD_Lean/actions/runs/47426483800/artifacts/15891181621) | `sha256:305a91e67c5777a8c1bf21170ce9e9a4f9c25a59942f0a2c6827479dc8162ead` |
| [qualify-shock-16-0.5-ssprk3](https://github.com/rois1995/CFD_Lean/actions/runs/47426483800/artifacts/15891032203) | `sha256:e100424abf4fd971c2b15761c4720966052ed0bec783af03b3ec59e6f693d0e5` |
| [qualify-shock-64-0.5-fe](https://github.com/rois1995/CFD_Lean/actions/runs/47426483800/artifacts/15890962482) | `sha256:f2ff0b26f4e728c9a9ed3d7070b9f832da467a77e6670e1b1959924799a0c77c` |
| [qualify-shock-64-0.5-ssprk3](https://github.com/rois1995/CFD_Lean/actions/runs/47426483800/artifacts/15890778879) | `sha256:31d76458432c2b14f9be56aee369c079b5085a391868741a664c515cca547bac` |
| [scaling-reference-wave-16-0.5-fe](https://github.com/rois1995/CFD_Lean/actions/runs/47426483800/artifacts/15890845578) | `sha256:d51441eccf5bd7563c49a5670193f04442f0698d9e54bc385c619b537ec45f03` |
| [scaling-reference-wave-256-0.5-fe](https://github.com/rois1995/CFD_Lean/actions/runs/47426483800/artifacts/15891428113) | `sha256:c981c86b1b30b331e1167565b5773250dcfff819c63decdf85bfb8a0dbd7df92` |
| [scaling-reference-wave-64-0.5-fe](https://github.com/rois1995/CFD_Lean/actions/runs/47426483800/artifacts/15889399461) | `sha256:fa6c643ae229d3afb11d3d514b0bce5061ee1f41bc3be26915c94840f24073ba` |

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
for fixture in 'reference-wave 64' 'perturbed-wave 64' 'shock 16' 'shock 64'; do
  read -r name n <<< "$fixture"
  for method in fe ssprk3; do
    python3 "$oracle" "$name" "$n" 0.5 "$method" qualify
  done
done
for n in 16 64 256; do
  for k in 250 500 1000 2000; do
    python3 "$oracle" reference-wave "$n" 0.5 fe shadow --steps "$k"
  done
done
```
