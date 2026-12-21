# Strict blend on the frozen moving contact

The F9 contract requires the signed entropy increment in each cell to
be no greater than the corresponding first-order increment. It also
requires more than 90 percent of interior transfers to differ from
first order in the smooth order witness. This record concerns one
Forward Euler visit on the smooth moving contact with analytic
far-field samples, gamma 1.5, pressure 1 and velocity 1/4.

| Method | Interior transfers above the comparison tolerance at 16, 32, 64, 128 cells | Interior residual slope | Boundary residual slope |
| --- | --- | ---: | ---: |
| MUSCL van Leer with strict blend | 0/15, 0/31, 0/63, 0/127 | 1.04732 | 0.05066 |
| WENO-JS5 with strict blend | 0/15, 0/31, 0/63, 2/127 | 1.04732 | 0.05066 |
| MUSCL van Leer with EPO | 13/15, 29/31, 61/63, 125/127 | 2.02054 | 1.96438 |
| WENO-JS5 with EPO | 15/15, 31/31, 63/63, 127/127 | 5.03864 | 3.99477 |

The strict blend failed the spatial order and active-transfer criteria.
The first failure is visit 0. The EPO rows are measurements of the
one-dimensional spatial residual, with separate entropy checks on the
recorded Forward Euler visits. Equal-time SSPRK3 controls and the
full planar refinement are separate obligations.

For exact-real updates on decoded transfers, the supporting entropy
tangent gives a lower bound for the candidate-minus-first-order
budget. Summing the cells cancels the interior mean entropy transfers.
For an oriented interior face the resulting tangent coefficient,
after division by the positive timestep, is the change in conserved
transfer paired with the difference of the entropy variables at the
neighbor and owner first-order updates. For a boundary face it is
paired with the difference between the owner input entropy variables
and the owner first-order update entropy variables. When every
coefficient is nonnegative, any positive factor on a face with a
strictly positive coefficient violates the global budget and therefore
a cell budget. The Lean statement is
`CFDLean.Exec.FV.Contracts.EulerHO.blend_global_positive_tangent`.
The claim concerns that affine exact-real change. The native
comparator applies to the actual rounded stage states.

Claude Opus 5.5 at medium effort reviewed the signs, independently
recomputed representative grids and confirmed the obstruction on the
reviewed one-dimensional traces. Session
`721772d4-a30f-4da8-94d9-02c2b909340c` exited with code 0 on
2026-12-21 UTC. The review record has SHA-256
`e4dee92060c2b39ea461caef51384a638ce4a1dd1ce0e0ccbf777b6e2542b24a`.
The scope is the first Forward Euler visit on these data and the
strict blend remains available for comparison.

## Reproduction

From an isolated installation, generate four cases for each
reconstruction with the distributed numerical inputs and run the
compiled driver. The development oracle reads the resulting traces.

```sh
repo=/absolute/path/to/CFD_Lean
prefix=/absolute/path/to/installation
work=$(mktemp -d)
cd "$work"
for method in muscl weno-js5; do
  for cells in 16 32 64 128; do
    dt=$(python3 -c 'import sys; print(1 / (64 * int(sys.argv[1])))' "$cells")
    name="smooth-$method-$cells"
    python3 "$repo/scripts/f9_smooth_contact.py" 1 "$cells" "$method" \
      --correction blend --dt "$dt" --output "$name.json"
    "$prefix/bin/fv1d" --case "$name.json" --output "$name"
    "$prefix/bin/fv1d" --case "$name.json" --f9-verify "$name"
  done
done
python3 "$repo/scripts/f9_blend_witness.py" "$work"
```
