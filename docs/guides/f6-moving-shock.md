# Capture the moving Euler shock benchmark

The supplied case uses first-order Rusanov and SSPRK3 on 64 uniform
periodic cells. It provides eight fixed steps with a final exact time
of `1/128` on the unit mesh and `1/4` in the reference coordinates.
Its physical measurement window `[-1,1]` is bounded by faces 30 and 34.
The exact reference shock starts at zero and moves right with speed one.

From the isolated installation root, capture the first segment and
continue the same run using its original checkpoint.

Set `install_dir` to the installed generation and run the example from a writable directory outside it.

```bash
install_dir=/usr/local/lib/cfdlean/qualified/current
mkdir -p "$HOME/cfdlean-runs"
cd "$HOME/cfdlean-runs"
case_file="$install_dir/share/cfdlean/f6/e1-moving-shock-trace.json"
"$install_dir/bin/fv1d" --case "$case_file" --f6-capture runs/shock --f6-stop-after 4
"$install_dir/bin/fv1d" --case "$case_file" --f6-capture runs/shock --f6-resume runs/shock/checkpoint.json
```

The completed capture includes these fields alongside the segment digest
and native clock word.

```json
{
  "schema_version": 1,
  "status": "unverified",
  "capture_status": "complete",
  "prefix": 8,
  "exact_time": "1/128",
  "physical_exact_time": "1/4",
  "pde_error_status": "not_computed",
  "boundary_validity": "pending"
}
```

The checkpoint holds the native boundary rule, reference plateaus,
unit face and width words, coordinate and clock transforms and case
and executable digests. Each segment carries the ordered binary64
stages and the exact clocks of the three forward Euler visits.
The gas parameter in the reference is the exact rational `7/5`.
The native gas parameter is the saved binary64 word for `1.4`.

Read the capture with the same case and executable using
`"$install_dir/bin/fv1d" --case "$case_file" --f6-verify runs/shock`.
The verification proceeds from the original checkpoint in segment order.
The benchmark's metadata is bound to the case and plan. Changing a
window index in a copied checkpoint, even with updated segment hashes,
causes `pde-benchmark-metadata`. Using the supplied nine-step negative
case causes `pde-benchmark-scope` at capture.

The capture is intended for componentwise comparison to the exact
reference on a validated measurement window. The report keeps the
boundary and PDE validity fields explicit while those checks are pending.
The native periodic seam is at physical coordinate `-16`/`16`.
The provisional first-order access range for the comparison is cells
6 through 57. The [frozen amendment](https://github.com/rois1995/CFD_Lean/blob/91914556d35160c36ab9fbd81b98fec8cec5ba56/specifications/CONTRACTS-FV-LONG-HORIZON-euler-shock-proposal.md)
records the assumptions for later validity and PDE-error checks.
