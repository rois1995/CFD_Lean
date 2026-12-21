# F9 reconstruction-budget discontinuity control

This supplementary control interprets the frozen v7 requirement for
changed factors on feasible discontinuous data. It retains the
original data, signed budget, resource caps and numerical thresholds.

At least one of the six runs must qualify. Qualification requires a
successful capture and native replay, and an interior face with
different decoded stage-input traces on the two sides at one of the
two prescribed periodic jumps. This face itself must have an applied
factor below one. The trial log must contain a rejected factor for
that face or the all-high trial, with status `violated`, a strictly
positive lower endpoint of the budget residual, and an
`outward-interval` witness on an incident cell at the jump. An
interval-inconclusive or regime-refused probe does not qualify.
The same visit must retain a positive factor at an available
high endpoint with decoded applied transfer different from its
same-site low transfer at the frozen v7 component tolerance. A factor
of zero at the jump counts for the factor-change requirement. A
strictly fractional factor is supplementary evidence.

Use the three already recorded piecewise-constant periodic line cases
(density, pressure, and normal velocity jumps). Keep all six
reconstruction runs and all six uniform twins, including refusals.
Both versions use the eight original cells, gamma, reconstruction,
fixed FE step 1/256 and CFL maximum 1/4. The uniform twin repeats the
left primitive state on all eight cells and must capture and replay
with all factors one for the qualifying run.

Preserve the historical dt=1/256 overdraw comparisons and the earlier
midpoint and separated Gauss diagnostics. Repeat both Gauss
diagnostics and the overdraw comparisons on the exact candidate and
keep the older evidence with its own executable digest. The separated
case can measure the mixed open-law restriction. Its zero factor due
to the mixed regime cannot qualify as a jump-induced reduction.

Reuse the wire identity `same-entropy-record`. The original exact
per-face-zero path stays. For equal paired-state flux cancellation,
independently check the unchanged decoded output, all raw nodes equal
to the cell mean, both decoded arguments of each paired contribution
equal to that mean, and the exact sum of the signed rational
multipliers equal to zero. A contribution already certified by the
original per-face-zero check may contribute zero. A shared conserved
flux without these state and charge checks gives no exact identity.

If all six attempts fail, retain their reasons and prepare a reviewed
fixture supplement before using another family for acceptance.

Retain every candidate outcome of the runs, twins, repeated Gauss
diagnostics and overdraw comparisons, including failures and refusals
with their reasons. No threshold or test is relaxed after a result.
