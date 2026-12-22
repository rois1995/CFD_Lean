# F9 supplementary discontinuity test with one cut cell

Preserve all twelve periodic aligned runs and their outcomes under
the interpretation v3, the two distinct Gauss demonstrations and
historical overdraw diagnostics. The aligned results may not count
if none satisfies that interpretation. This supplement uses the
same definition of localized factor change, signed budget violation,
positive replay, material activity and uniform twin. It changes no
Euler algorithm, arithmetic, threshold, budgets, or resource caps.

Use the same periodic Euler line, eight cells, gamma 1.4, three
pairs of primitive states, two reconstructions, component tolerance,
Forward Euler step 1/256 and CFL maximum 1/4. Move the physical
discontinuity at 1/2 into cell index 4 by a fraction of that cell.
Run each left fraction 1/4, 1/2 and 3/4, fixed equally for all three
state pairs and both reconstructions. The periodic seam discontinuity
remains at its original face. All other cells have their original
constant left or right state. The cut cell contains the conservative
average alpha times the left conserved state plus one minus alpha
times the right conserved state. Build the density, momentum and
energy of both states over the rationals using gamma=7/5 and the
prescribed primitive fields, form the average exactly, and convert it
back to primitive rational expressions for the public binary64 case
interface. The center evaluator emits the projected row as its
cell value. Verify those decoded initial words against the rational
average at the existing component tolerance. Record the exact
projected reference and the actual decoded words separately.

The transition at the cut cell is spread over its two bordering
faces. Its prescribed discrete jump faces are 3 to 4, 4 to 5 and
the periodic seam 7 to 0. A reduced factor counts only at one of
these faces with distinct decoded input states and with the
positive-lower-bound rejected probe on one of its incident cells.
Use the same unreduced left-state uniform twins as the aligned
family. Require at least one of the eighteen projected cases and its
twin to meet all criteria. Keep all eighteen outcomes, all original
outcomes and the first reason for each failure or refusal. No
threshold or fixture is adjusted after any result. This suite is in
addition to the aligned measurements and does not change how those
are assessed.

The aligned outcome archive has SHA-256 02aa56ebc18b06d0e47d2946b79896d6db48f80079a6bf259dce025f20430e7d.
Its fv1d executable has SHA-256 d6e91070874a80d76adf22cf7af8f6d865e3462294880f17a5ee04163db23c5b.
