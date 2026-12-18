# Euler runs with physical boundaries

The physical route runs first-order Rusanov Euler in the compiled
`fv1d` and `fv2d` drivers. It supports a bounded line or oriented
indexed cells in a rectangular or sheared Cartesian mesh. Select it
with `boundary_condition.kind = "euler-physical-v1"`. Use a fixed
positive timestep, FE or SSPRK3, and `cfl_max` at most one half.

The F8 CI install-test artifact contains `f8-product.tar` and its
SHA-256 file. From a writable directory outside the checkout, verify
and unpack the archive, then use its compiled drivers.

```bash
sha256sum -c f8-product.tar.sha256
tar -xf f8-product.tar
install_dir="$PWD/f8-product"
case_file="$install_dir/share/cfdlean/f8/channel-2d-ssprk3.json"
"$install_dir/bin/fv2d" --case "$case_file" --output channel
"$install_dir/bin/fv2d" --case "$case_file" --f8-verify channel
```

The two commands produce statuses like these.

```text
{"schema_version":1,"status":"complete","steps":8,"trace":"channel/f8-trace.json"}
{"schema_version":1,"status":"verified","steps_verified":8,"level":"per-step-real-and-native-replay", ...}
```

Use the same installed executable and the same case file for
capture and verification. The verifier checks the binary, case,
mesh and trace digests before accepting a complete replay.

## Boundary conditions

Each external incidence has one outward area vector, one owner
and one patch. The indexed schema requires a `center` point for
each boundary record. The reader checks it against the exact
midpoint of the associated geometric edge. The bounded line
uses the two endpoints and outward areas −1 and +1.

Patch kinds are `slip-wall`, `symmetry`, `open` and
`far-field`. Select the slip-wall realization with `pressure`
or `reflected-rusanov`. Symmetry uses the reflected realization.
Both wall realizations supply pressure momentum transfer and
zero mass and energy transfers.

The open policy chooses one of four inward or outward acoustic
regimes at each actual FE stage. Fields are `rho`, `p`, `vx`
and, in 2D, `vy`. Their values may be numeric or expressions
in the physical coordinates and stage time. An inlet uses
the prescribed thermodynamics and velocity data. Subsonic
outflow uses the prescribed pressure in momentum only.
Supersonic outflow uses the owner state. Far-field uses a
full-state Rusanov transfer. The report lists each field actually
sampled by the selected branch. The verifier refuses sonic or
stagnant open selection and a nonfinite demanded sample.

```bash
"$install_dir/bin/fv2d" --f8-face-check \
  "$install_dir/share/cfdlean/f8/face-2d-open-sub-out-open.json"
```

That fixture produces outward energy transfer `343/512`.
Putting the outlet pressure into its energy flux would
change the result by `7/256`.

## Reading the report

- Native stages record the actual binary64 inputs and outputs,
  the coefficient and realized transfer per incidence, and
  the signed component-balance defect. Positive boundary
  transfers point outward.
- Reference stages start each exact step from the decoded native
  step input. They use the recorded timestep and the checked
  stage choices, with FE times `t`, `t+dt`, `t+dt/2` and weights
  `1/6`, `1/6`, `2/3` for SSPRK3.
- The reference entropy report bounds the signed outward
  entropy contributions, nonnegative interior dissipation and
  the temporal Bregman remainder. The bound includes that
  remainder. A nonpositive upper budget certifies the signed entropy inequality.
- The moving-shock measurement window verifies the fixed-schedule
  numerical dependency cone. It records the rational reference
  shock and the exact sum of the native timestep words.
  Its guarantee concerns the numerical stencil on that window.
- The vortex cases use the explicit `empirical` evidence setting.
  Their receipt binds the analytic crossing time and the computed
  response at the common final time.

Exit status 0 denotes an accepted operation, 2 a refusal, 3 an
inconclusive enclosure and 4 a report resource limit. A refusal
during a step includes the step number and FE label. After a later
refusal, the trace has status `partial` and contains the completed steps.
Replay checks that prefix and reproduces the first refusal. The receipt
then includes `prefix_verified` and the covered step count. A required
exterior sample failure also identifies the incidence, patch,
field and attempted field sequence.

Existing periodic and indexed copy-owner case files retain their
default dispatch. The physical selector accepts fixed schedules
only. Verification of a saved F8 certificate requires the generating
binary.
