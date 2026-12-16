# Capture, resume and verify a periodic run

The optional version 1 `segmented_certificate` case section uses a positive
`fixed_dt` written as a rational string that binary64 represents exactly,
a `segment_steps` limit from 1 to 128, and an `initial_precision_bits` rung
from the selected method's precision ladder. The `time.steps` schedule
selects the final checkpoint. The installed commands use the original
Burgers and Euler Rusanov/SSPRK3 routes on uniform 1D and square periodic
2D grids. They retain the historical arithmetic and defaults for ordinary
case files.

Set `install_dir` to the installed generation and run the example from a writable directory outside it.

```bash
install_dir=/usr/local/lib/cfdlean/qualified/current
mkdir -p "$HOME/cfdlean-runs"
cd "$HOME/cfdlean-runs"
case_file="$install_dir/share/cfdlean/f6/e1-contact-first-order-100.json"
"$install_dir/bin/fv1d" --case "$case_file" --f6-capture runs/contact --f6-stop-after 32
"$install_dir/bin/fv1d" --case "$case_file" --f6-capture runs/contact --f6-resume runs/contact/checkpoint.json
"$install_dir/bin/fv1d" --case "$case_file" --f6-verify runs/contact
```

The example verifies 100 steps from the decoded initial state at time
`25/128`. The binaries accept `--f6-stop-after` only at a complete segment
boundary or at the last requested step. The resume operation checks the
case, executable, ordered journal and actual native states before adding
new data. The journal includes the immutable `checkpoint.json`, the
committed `manifest.json`, and the ordered `segment-N.json` files.
Each segment stores the six states emitted by SSPRK3 and the three
forward Euler visits. The manifest is updated after a complete segment
file has been published. A temporary file that survives an interruption
has no entry in the committed chain.

A successful direct verification writes `enclosure-witness.json` with
its digest in the report. That witness links inherited interval endpoints
to the native segment hashes and their precision. On reuse, the checker
recomputes the evidence from the original case and checks the supplied
witness against the completed replay. The SHA-256 digests are part of
the record's provenance. The discrepancy and admissibility guarantees
come from the arithmetic checks.

## Replay selection

- `direct` uses enclosures of the corresponding discrete real trajectory.
  At a higher precision the previous complete segment's enclosure can be
  expressed outward at the new precision. When it cannot support the
  remainder, the verifier can recompute from genesis. The attempt report
  gives the entry checkpoint and precision.
- `weighted-l1-shadow` uses the inherited scalar contraction radius for
  uniform first-order Burgers when the shared-domain and CFL checks hold.
  The checker expands each decoded center by the inherited radius divided
  by the cell width. It audits all six interval stages from that entry box.
  The width and both discrepancy bounds cover the exact trajectory from
  the original initial state.
- `direct-shadow-experiment` compares the supported scalar direct and
  shadow routes. `characteristic-experiment` compares first-order Euler
  conservative enclosures with a version using E1W-E coordinates and
  checked inverse transformations. The latter reports the measured
  widths of the coordinate round trips. It does not apply the separate
  E1W-E derivative/Lipschitz bound.

Capture reports are `unverified`. A full successful verification reports
`certified`. A replay of every committed segment in a shorter journal
reports `partial` with its exact covered prefix and exits successfully.
This also gives the covered prefix after capture hits the trace-size cap.
The resource report gives the last known prefix, exact simulation time,
phase, stage, route and precision. Capture uses the 53-bit binary64
significand. Replay reports the interval grid precision. An elapsed-time
stop retains the last position emitted by the run, including an entry
position when the first segment has yet to complete. Its slot describes
the last completed stage when one is available.
Exit codes 1, 2, 3 and 4 respectively identify proved numerical
refusal, invalid input or trace, inconclusive enclosure and resource
exhaustion. The `cfdlean-f6-replay --control NAME` executable runs the
numerical decision fixtures named by the matrix, including uncertainty
at an upper limit, a positive floor and a sign test.

[Acceptance matrix](../../specifications/CONTRACTS-FV-LONG-HORIZON-matrix.json) ·
[Moving shock example](f6-moving-shock.md)
