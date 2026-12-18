# Checked Rusanov face policies

Both Euler drivers accept `scheme.rusanov_speed` on first-order Rusanov
runs with uniform periodic geometry. `fv2d` uses the square Cartesian
route. Use forward Euler (`"fe"`) or `"ssprk3"` and set
`time.cfl_max` to at most `0.5`. Omit the policy key to use the historical
default and output.

| Value | Selection and guarantee |
| --- | --- |
| `endpoints` | Historical per-face coefficient. A successful direct check proves the face inequality. |
| `wave-bound` | Upper wave estimate for an ideal gas with `1 < gamma <= 5/3`, a positive no-vacuum gap and the physical pressure root of the Riemann problem. The driver also checks the face inequality at the selected speed. |
| `greedy` | Start at the checked wave bound. Test rounded candidates in reciprocal speed and retain the last successful improvement. The report records unsuccessful or inconclusive probes and a seed that remains selected. |

An F7 opt-in requires `--output DIR` to save a run or `--f7-verify DIR`
to verify one. High-order, nonuniform, nonperiodic, alternative-flux,
F6 and MD64 capture combinations are outside this interface. Set snapshot frequency with
`--snapshot-every`. F7 refuses case-level snapshot frequency and sampled
`exact_solution` settings. The case
digest covers the original file, including the policy key. The wave-domain
range applies to the exactly decoded binary64 value of gamma.

Set `install_dir` to the installed generation and use a writable directory.

```sh
mkdir -p runs
line="$install_dir/share/cfdlean/f7/mild-1d-ssprk3-greedy.json"
plane="$install_dir/share/cfdlean/f7/mild-2d-fe-wave-bound.json"
"$install_dir/bin/fv1d" --case "$line" --output runs/line
"$install_dir/bin/fv1d" --case "$line" --f7-verify runs/line
"$install_dir/bin/fv2d" --case "$plane" --output runs/plane
"$install_dir/bin/fv2d" --case "$plane" --f7-verify runs/plane
"$install_dir/bin/fv2d" --f7-face-check "$install_dir/share/cfdlean/f7/positive-phi-2d.json"
```

The positive run prints a version-1 JSON status with
`"status":"accepted"`, the requested and actual policy, the binary and
case SHA-256, and `steps_verified`. Verification adds
`"verified":true`. The last example exits 2 with
`"reason":"positive-entropy-defect"`. It uses a supplied binary64 speed
word to test a face in isolation.

`f7-face-report.json` stores ordered steps and all forward-Euler stages.
A face record binds its orientation, length and adjacent state words to
the area-weighted speed word, transfer, pressure and density margins
and signed interval for Φ. Binary64 words are unsigned decimal
representations of the 64 bits. Exact quantities are rational strings.
The reference stage input, FE output and final one-step output digests visit cells in slot order and components
in density, x momentum, y momentum and energy order. Each rational adds
a sign byte (1 for negative), then unsigned numerator magnitude and
denominator. Each integer has a four-byte little-endian length and the
shortest little-endian payload with one byte for zero. Each greedy probe
stores the rounded coefficient word, or null if rounding failed, and
its outcome in order. The exact proposed reciprocal is reconstructed
from the seed and outcome history. Replay independently checks the selected
coefficient, the feasible prefix and the refused suffix, with per-probe
checks when the suffix lacks a positive-defect witness. The first is four times the seed
reciprocal. Each subsequent probe bisects the accepted-to-upper interval,
updating the accepted reciprocal only on a verified improvement.
The real normalized CFL is `dt * sum(area_coefficient)/(2*V)` and
the real convex CFL is twice that quantity. Replay recomputes both
the actual native preparation and the associated exact stages initialized
from each recorded native step input. It checks the coefficient-to-speed
relation, each ordered incidence and the equality of each rational
cell update with the corresponding FE output. It binds the final real
FE/SSPRK3 output to the cell entropy bound with outward transfers.
The guarantee covers these one-step references. Arithmetic error accumulated over the trajectory
and error against the PDE require separate estimates.

Outcomes use exit 0 for an accepted run or check, exit 1 for a historical
case-reader error, exit 2 for a refusal or incompatible route, exit 3
for an inconclusive interval and exit 4 when a resource cap is exceeded.
An incomplete run carries no accepted face report. The installation
matrix records observed entropy, density variation, dissipation,
timestep and replay cost with the same physical time in each comparison.
The independent test samples the frozen initial data and recomputes the
native face transfers, ordered scatter, FE words and CFL across the run.
It reconstructs the rational reference at the first, middle and last
steps. The compiled verifier checks every reference stage. The study
comparison artifact gives the same-time density, velocity and pressure
profiles, pairwise cell-weighted L1 distances, the contact spread in
cells between 5% and 95% of the initial density jump, and the smooth
wave’s first density-mode amplitude ratio.

See the [contract](../../specifications/CONTRACTS-FV-EULER-FACE-proposal.md)
and [installed matrix](../../specifications/CONTRACTS-FV-EULER-FACE-matrix.json).
