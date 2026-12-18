# Upgrade to CFD_Lean v0.6.0

Existing case files retain their default flux, boundary behavior and
output. The new options are opt-in. From a writable directory, set
`install_dir` to the absolute path of the installation.

## Checked periodic Euler faces

Use `scheme.rusanov_speed` on first-order Rusanov Euler runs in 1D or on
the square Cartesian 2D route. The installed SSPRK3 cases exercise each
policy at the same target time.

```bash
for policy in endpoints wave-bound greedy; do
  case_file="$install_dir/share/cfdlean/f7/mild-1d-ssprk3-$policy.json"
  "$install_dir/bin/fv1d" --case "$case_file" --output "line-$policy"
  "$install_dir/bin/fv1d" --case "$case_file" --f7-verify "line-$policy"
done
```

A successful replay emits `"status":"accepted"`, `"verified":true`, the
actual policy, and the matching case and executable digests. The saved
report carries the per-face speed, states, admissibility margins and
signed interval for the entropy defect. The wave-bound and greedy
policies require the checked ideal-gas domain. The installed
`positive-phi-2d.json` face control exits 2 with
`positive-entropy-defect`. [Face policy guide](f7-euler-face-policies.md)

## Euler channel with physical boundaries

Choose `boundary_condition.kind = "euler-physical-v1"`. Use first-order
Rusanov, a fixed timestep, FE or SSPRK3, and `cfl_max` at most one half.

```bash
case_file="$install_dir/share/cfdlean/f8/channel-2d-ssprk3.json"
"$install_dir/bin/fv2d" --case "$case_file" --output channel
"$install_dir/bin/fv2d" --case "$case_file" --f8-verify channel
```

The example verifies eight steps and returns
`"level":"per-step-real-and-native-replay"`. The trace binds the binary
and case to the signed outward transfers at each stage and the
integrated ledgers for each boundary patch. The real entropy balance
includes the temporal remainder. Its guarantee applies separately to
each reference step initialized from the decoded native input.

The saved trace is checked against the generating executable. To
exercise a physical-boundary refusal, run the supplied stagnant open
face.

```bash
"$install_dir/bin/fv1d" --f8-face-check \
  "$install_dir/share/cfdlean/f8/face-stagnant.json"
```

This exits 2 with `"reason":"stagnant-open"`. Consult the supplied acceptance matrices under
`share/cfdlean/f7` and `share/cfdlean/f8` for the expected status and
scope of each case. The F8 moving-shock diagnostic checks numerical
dependence inside a fixed-schedule window. The explicitly enabled
vortex cases produce empirical observations. [Physical-boundary guide](f8-euler-boundaries.md)
