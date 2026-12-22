# F9 strict blend simultaneous overdraw negative control

Add an explicit native witness to the frozen F9-BLEND requirement
to reject overspending a common cell budget. Keep the original
accuracy witness, the strict mathematical comparator, the factor
procedure, every original fixture, and existing budgets. This is
a supplemental refusal fixture. It changes no calculation.

Use a uniform eight-cell periodic line and an 8×8 periodic square.
For 2D repeat the same eight primitive states across rows and set
transverse velocity to zero. Set gamma 3/2, Rusanov legacy endpoints,
MUSCL van Leer, strict blend and one prescribed FE step at 1/256,
with CFL max 1/4. Sample at exact cell centers. The eight dyadic input
triples (density, normal velocity, pressure) are

  45/32, -7/32, 35/32
  31/32, 19/32, 39/32
  18/32, -9/32, 18/32
  28/32, -15/32, 36/32
  17/32, -1/32, 18/32
  29/32, 12/32, 17/32
  29/32, 12/32, 35/32
  25/32, 18/32, 20/32

The deterministic exploratory search used a fixed seed and observed
this distinct case at attempt 11205. Keep its discovery log distinct
from renewed independent and installed verification. No inference
about the frequency of overdraw follows from it.

At the first visit find the oriented 1→2 and 2→3 faces by owner and
neighbour, using the actual recorded low and high transfer words.
On the accepted low update, consider the two distinct corrections:
the first uses the factor actually accepted on 1→2 and the second
uses factor 1 on 2→3. All other changes are zero. Independently
check correct real-state inclusion, positive density and pressure,
and the signed difference with each correction separately under the
frozen mean entropy functional. Require a strictly negative upper
bound at each affected cell for each separate correction. Under
both corrections require a strictly positive lower bound at shared
cell 2, using the identical old means and signed flux mode. Compute
each entropy and entropy-variable pairing from the decoded binary64
words with the existing independent rational interval oracle at its 400-bit grid. Keep the
exact intervals as evidence. Require the actual 2→3 factor pass to
reject its factor-1 probe with blend-entropy-budget-exceeded while
retaining the update it independently verified.

Also require native replay of the unmodified trace. Replace the first
two trial factors by the independently tested pair in a mutated
trace (or update the second to its refused factor when the first is
already the tested accepted value). Rehash the canonical run
envelope and require F9 replay to refuse. Keep the independently
computed simultaneous budget result and the solver's actual refusal
distinct from this trace mutation. The accepted replay retains its
original applied factors and signed ledger.

Expose both cases as short staged installed fixtures and deterministic
controls, running within 600 s and 4 GiB as before. Bind the measured
native occurrence to the explicit simultaneous-overdraw key, retaining
case, executable, ordinary trace, probe and result identity. The
full ordinary report supplies these probe fields.
No source changes to the Euler calculation or strict budget and no
change to the F9-ORDER or cumulative acceptance conditions.

## Independent freeze

Opus 5.5 medium, read-only plan session
`28b93fdb-33ce-460d-ae70-c9f8a51c8051`, exit 0, froze the added
control at source `96dfaa07f15489e18f2fbab8b9a44a12f6ac9206`.
The original exact scope digest is
`bbed10f455d107e2ac02629109e173e36b0b1b5400ab43b8907240c93263067b`.
Use the recorded applied words of the accepted 1→2 correction. For
2→3 use the high transfer words for the refused factor 1. Mutate
only the 2→3 factor and require exit 2 with
`f9-stage-ledger-mismatch`. Retain the exact rational bounds for
each affected cell in the evidence.
