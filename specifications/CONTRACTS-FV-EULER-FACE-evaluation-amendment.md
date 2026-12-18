# F7D evaluation and replay amendment

The original four frozen files and their 44 rows stay at proposal revision
`2928f678aeb9c54b12457265744c71cf2cee19de`. The implementation uses
the following evaluation identities. Acceptance thresholds, physical times,
precision caps, process counts and the 300-second limits are unchanged.

## Principles compliance

The shared ordered finite-volume kernel, native guarded driver, tableaux,
and historical binary64 arithmetic remain authoritative. F7 keeps its
finite-support rational replay behind the Euler face interface. Review the
new arithmetic and trace bindings in the exact F7 candidate. Each stage
materializes the existing ordered scatter vector once. Reading that vector
by cell slot is the definition of the existing scatter field, so the
arithmetic and face order stay fixed.

## Logarithm

After binary range reduction use the exact rational anchor
`1 + floor(128 * (q - 1))/128`. Evaluate the anchor with the frozen
64-term or 128-term dyadic enclosure. For the ratio to that anchor, the
atanh argument is in `[0, 1/256]`. Group the correction series tail in
one positive geometric remainder after 12 terms at 160 bits and 23 terms
at 320 bits. Its bound is below one unit of the respective dyadic grid.
Check this small-argument condition before returning an enclosure.
Add the anchor and correction with outward rounding. This applies the
same real logarithm identity, so the exact input and interval inclusions
still govern all decisions. The equality and remainder bound are checked
by Lean. Keep both precision attempts and classify unresolved decisions
as inconclusive.

## Greedy replay

Generation evaluates each proposed speed in the frozen reciprocal search.
Replay reconstructs the proposals and rounded coefficient words, checks
the finite search order and budget, and independently certifies the seed,
selected word, active forward stages and exact reference stages. Earlier
verified improvements lie in the feasible reciprocal prefix of the
selected value. When a positive-defect witness exists at the largest
refused speed, all slower refused speeds lie in the infeasible suffix.
Otherwise replay checks each documented refusal. It also recomputes
inconclusive probes. Replay checks the case's own CFL limit in every
native stage. For nonuniform exact reference stage inputs, try the same
outward face check directly on dyadic inclusions before evaluating
exact rational pressure for the contact identity. Identical states use
the exact branch, and undecided defects may use the exact contact
identity at the same precision. The returned reference evidence must
prove the same admissibility, signed defect enclosure and face condition.
Apparent numerical agreement carries no guarantee if any required
identity, sign or coverage check is missing.

The report version remains 1. Its probe encoding records the ordered
coefficient words and outcomes. The verifier derives the rational proposal
at each position from the seed and this history. Exact reference inputs
use the signed numerator and positive denominator byte encoding described
in the installed guide. Empirical binary64 diagnostics use unsigned
decimal word strings so their identities survive JSON round trips.

## Checked cell updates

Construct the cached first native stage in the shared replay entry point.
The result binds the native replay to that preparation, the actual
timestep and all subsequent stages. Require every effective reference
speed to equal its decoded coefficient divided by the positive decoded
face length.

For each exact reference cell, bind its ordered outward incidences to the
replayed faces. Check the centre state, closure of the weighted normals,
the normalized rate and equality of the rational Rusanov update with the
reference FE output. The certificate uses the shared Rusanov flux. These
rational checks establish the hypotheses of the existing real cell
entropy result. The composition binds the initial admissible state and
the final FE value or final SSPRK3 blend. The real inequality uses outward
entropy transfers with weights 1 for FE and 1/6, 1/6 and 2/3 for SSPRK3.

The version-1 candidate report adds the exact FE forward and final
one-step output digests using the existing rational byte encoding.
The installation oracle compares them at the first, middle and final
sampled steps. Supplement the speed mutation with an altered effective
speed at fixed coefficient and the missing-face mutation with an altered
output digest. The frozen cases, physical targets, precision,
enclosure criteria and row limits remain in force. The guarantee
covers each decoded one-step reference initialized from a native
input. It does not bound accumulated arithmetic or PDE error.
