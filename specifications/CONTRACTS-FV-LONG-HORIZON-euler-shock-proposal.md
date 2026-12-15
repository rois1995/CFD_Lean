# F6 · Moving Euler shock benchmark amendment

The owner's 2026-12-15 direction adds an exact-reference benchmark to the
[frozen F6 contract](CONTRACTS-FV-LONG-HORIZON-proposal.md). Retain the
existing Euler-contact and Burgers minimums, precision ladders, budgets,
campaign entries and native pin scope. This amendment adds a case, a
trace metadata record and three installed acceptance rows. It introduces
no solver algorithm, real boundary condition or PDE-error result.

## Reference and scope

The laboratory package is `pde-research-pkg3-06adbd39e476.tar.gz`, SHA-256
`ec7abcd64c2322ce854db17e6bb69c8d2fe0977afe234f07555fd23469c4f19f`.
Use `REPORT_INTEGRATION.md` §§1–4 and the named declarations in
`PDEResearch/ShockData.lean` and `PDEResearch/EulerShockWeak.lean`. The unbounded Euler 1D reference is the
piecewise constant shock at \(x=t\), with \(\gamma=7/5\), initial shock
location 0 and conservative order \((\rho,m,E)\). The exact left and
right states are \((1,3,44/7)\) and \((8/3,14/3,509/42)\). The laboratory
proves `UL_eq`, `UR_eq`, `rankineHugoniot`, `lax1`,
`shock_isWeakSolution` and `shock_isEntropyAdmissible` for its
definitions and entropy convention. The latter uses mathematical
entropy \(-\rho(\log p-\gamma\log\rho)\). Reference flux-minus-speed
times state is \((2,47/7,103/7)\) on either side. Use these results
when wiring the PDE comparison, subject to the formal product/lab
bridges, and preserve the package provenance. F6 ships the original
benchmark data and observes the product trajectory. It does not import
laboratory proof code or make a claim about PDE uniqueness.

## Frozen execution and comparison data

Use `fv1d`, 64 uniform cells, center-sampled shock at unit coordinate
\(1/2\), first-order Rusanov, SSPRK3 and eight fixed steps with unit dt
\(1/1024\). Preserve the solver's existing primitive initialization
and binary64 evaluation, including the native gamma word from `1.4`.
The physical coordinates and times for the comparison are
\(x=32(x_{unit}-1/2)\) and \(t=32t_{unit}\). Genesis has no split cell.
The physical grid has spacing \(1/2\) on \([-16,16]\). The comparison
window \([-1,1]\) uses cells 30 through 33, with bounding face indices
30 and 34 (zero-based). The final unit time is \(1/128\), physical
time \(1/4\), and the shock lies strictly within cell 32. The reference
data include the rational gamma. The native configuration uses its
binary64 gamma word and native conservative words generated from the
primitive input. These quantities have separate fields.

The only active exterior rule is periodic wrap at the two ends of the
native mesh. There are no prescribed exterior states for the native
solver. The unbounded analytic shock has constant far-left and
far-right reference plateaus. Save these reference states, their
meaning, the native wrap face pairing, and the window indices. For
first-order local face updates with a prescribed dt, the provisional
dependency radius is one cell per FE visit and three per SSPRK3 step.
Eight steps give radius 24, and the padded window's resulting index
range is 6 through 57. Fixed dt is important because a global CFL
statistic may reject a step but must never choose dt or rescale the
update in this path. F6 records the data for checking this argument
and checks its integer bounds. The installed report keeps boundary
validity pending F8's proof against the actual dispatch. A change to
method, limiter, mesh, dt, stage layout or exterior rule requires its
own reach analysis before an error result is granted.

Add `segmented_certificate.pde_benchmark` as an optional selector
`euler1d-moving-shock-v1`. Its resolved versioned record lives inside
the digest-bound native checkpoint metadata. On capture and verify,
bind the selector to the stated fixed case and the actual Euler 1D
dispatch. Reject a selector with any inconsistent case, including on
`fv2d`. Cases without this selector retain their current behavior.
Use the normal `--f6-capture`, `--f6-resume` and `--f6-verify` flags.
Record the following in the journal and the verification report or
its linked digest-bound checkpoint:

- Case and binary identity, model, method requested and used,
  dimension, integrator, standard Rusanov, and unit face geometry
  and widths as binary64 words, including both end faces.
- Exact rational coordinate and time maps, comparison face indices,
  physical exterior interpretation, reference profile ID and provenance.
- Exact reference gamma, shock speed and initial location,
  reference left/right states, native gamma and actual genesis words.
- Ordered dt and native time words, the six actual binary64 state
  slots per step and the three FE visit identities and input times.
  The unit FE input clocks for a step beginning at \(t_n\) are
  \(t_n,t_n+dt,t_n+dt/2\), obtained from the ordered SSPRK3 tableau.
  Exact clocks come from decoding and summing the dt words.
- `pde_error_status = not_computed` and
  `boundary_validity = pending`, independently of the F6 machine replay.

## Acceptance and independent controls

`F6-E1-SHOCK-TRACE` binds to the installed matrix, entries
`e1-moving-shock-trace`, `reject-shock-window-metadata` and
`reject-shock-benchmark-plan`. Run isolated from any checkout. Capture
four steps, resume to eight, verify, then compare the trajectory against
an uninterrupted invocation. Check exact equality of every saved native
word and both final clocks. Assert exact rational geometry and time using
an independent decoder of the original bits. The initial density contrast
exceeds \(2^{-12}\). The last state differs from the genesis and all
eight steps have six slots. Use the existing Euler F6 arithmetic
budgets and start at 320 bits. Require full replay for this row. Its
cost cap is 300 seconds per row, including comparison and retries, with
existing depth, aggregate storage and memory limits. Add 900 runner
seconds to the prior exact aggregate cap for the three new rows.

Keep the case and executable unchanged while mutating the window face
in a copied checkpoint, and repair the successor digest chain. Verification
must reject it with `pde-benchmark-metadata` rather than report a PDE
result. As a second negative, request the selector with a changed
step count and require `pde-benchmark-scope` at capture before writes.
Both negatives have exit status 2. Add the positive case, standalone
commands, example output, and a description of the two negatives to the
installed usage guide.

F8 will tie the dependency analysis to the actual boundary and numerical
update, and exercise an entering exterior perturbation.
F13 is responsible for exact binary64 decoding bridges, componentwise
\(L^1\) and squared \(L^2\) integrals, and expressing validity controls
and coverage in its versioned report. F15 is responsible for reuse
and equivalence proofs for applicable laboratory results, and for
the declared PDE guarantees. A binary64 trajectory compared directly
with the analytic step is one measured field for the integral. Adding
the F6 discrete arithmetic budget a second time would change that
quantity. Consult the current laboratory report and status again at
the start of each filone.

## Principles compliance

Apply [7](../roadmap/PRINCIPLES.md#7-certificates-should-remain-composable),
[14](../roadmap/PRINCIPLES.md#14-a-formally-meaningful-run-needs-provenance),
[17](../roadmap/PRINCIPLES.md#17-new-equation-systems-enter-through-capabilities-not-solver-clones)
and [18](../roadmap/PRINCIPLES.md#18-arithmetic-precision-belongs-to-the-execution-backend).
Use the shared solver unchanged, the existing capture and interval interfaces,
and an external pure rational comparator for the installed checks. Preserve
accepted theorem statements, qualified release scope and old source maps.
Freeze this amendment before running the final benchmark, and review it
again with the full exact-head F6 integration.
