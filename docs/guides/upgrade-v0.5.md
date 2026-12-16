# Upgrade to v0.5

The v0.5 package adds checkpointed Burgers and Euler replay for periodic 1D and square 2D meshes. Existing v0.4 case files continue to use their existing numerics and timestep selection. Segmented replay uses the optional `segmented_certificate` section of the case file and a fixed dyadic timestep. The certificate covers discrepancy from the corresponding exact discrete scheme.

Install into a fresh generation using the approved installer for the package. From a writable directory outside the installed generation, the following commands reproduce the 1,000-step nonconstant Burgers MUSCL check. The first command commits the first 64 steps. The second resumes the same journal.

```bash
install_dir=/usr/local/lib/cfdlean/qualified/current
mkdir -p "$HOME/cfdlean-runs"
cd "$HOME/cfdlean-runs"
case_file="$install_dir/share/cfdlean/f6/b1-smooth-muscl-1000.json"
"$install_dir/bin/fv1d" --case "$case_file" --f6-capture runs/burgers --f6-stop-after 64
"$install_dir/bin/fv1d" --case "$case_file" --f6-capture runs/burgers --f6-resume runs/burgers/checkpoint.json
"$install_dir/bin/fv1d" --case "$case_file" --f6-verify runs/burgers
```

A successful replay reports `status` as `certified`, `prefix` as `1000`, `exact_time` as `125/32`, and the actual method as `muscl-vanleer`. The independent face-flux control in the release receipt distinguishes the recorded MUSCL forward visit from first order. The Euler contact example is distributed as `share/cfdlean/f6/e1-contact-first-order-100.json`. It verifies 100 steps through time `25/128`.

Each journal binds the executable and case digests. Verify a saved journal using the same installed generation. Use a new journal when you run a case with a different executable. Rollback selects a previous verified generation and its own authority records.

The [segmented replay guide](f6-segmented-replay.md) describes the checkpoint files, verification modes and exit codes. The [moving shock example](f6-moving-shock.md) explains the exact geometry and time recorded for later comparison to the PDE.
