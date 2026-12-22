# F9 · Partition the sheared SSPRK3 verification job

Request an independent freeze of an operational CI partition on
`134ca4b24a831c8f1fb27662f6a19a8d945b2863`, tree
`ab00bfa9973f0b495747e1a9b1750c7df7d25dc3` (#430).
The sheared SSPRK3 job in [run 51092158351](https://github.com/rois1995/CFD_Lean/actions/runs/51092158351)
reached the 60-minute deadline twice on #429 head
`24ae66c2748d0a0904d2b4c86b51110c5299ecba`, tree
`a273d259a71ce893418c49c41b7816a501f2ab5f`. The diff from #429
to this proposal's base leaves the workflow and both installed
geometry verification scripts unchanged. The aggregate failed
its installed-job precondition in each attempt.

Attempt 1 preserved 631 of 640 complete receipts and 632 traces.
Attempt 2 preserved 638 complete receipts and 640 traces. All 631
earlier receipts and their traces recur byte for byte. The two
missing receipts share the prefix
`f9-reconstructed-periodic-sheared-weno-js5-na-blend-reconstruction-greedy-ssprk3-`
and end in `cfl-adaptive-final` and `cfl-fixed-final`. Keep both
partial artifacts and their attempt identities. Replace the single
overloaded job with two verification shards.

## Principles compliance

Apply [block composition](../roadmap/PRINCIPLES.md#block-composition-and-conflicts)
to the existing installed replay runner. The same geometry, data
factory, executable, capture, replay, independent checks, negative
controls and receipt reader apply to every selected input. The
verification scripts perform a partition by source position.
The production drivers and [F9 result map](CONTRACTS-FV-EULER-HO-results.json)
stay on their existing execution paths.

## Block coverage

- Inventory: 134ca4b24a831c8f1fb27662f6a19a8d945b2863, derive rows from scripts/check_f9_periodic_reconstruction.py for periodic-sheared and ssprk3. Enumerate the quotient by position modulo two before any per-row work. Match both shard case-name sets and their union to the current full group.
- Cases: periodic-sheared-ssprk3-0, periodic-sheared-ssprk3-1, inherited
- Cover: periodic-sheared-ssprk3-0 | positions 0, 2 and successive even indices, all fixed-dt and cfl-fixed-final combinations | 320 unique matching cases, same capture, replay, comparators and mutation tests with a separate artifact name
- Cover: periodic-sheared-ssprk3-1 | positions 1, 3 and successive odd indices, all cfl-fixed-steps and cfl-adaptive-final combinations | 320 unique matching cases, same capture, replay, comparators and mutation tests with a separate artifact name
- Cover: inherited | all other groups, and the original full group through its development runner | original route names, order and controls, and a single visit to each case in the default all-groups runner

## Claims and hypotheses

The union is the 640 source rows and the intersection is empty.
Each row keeps its existing case name and operands, installed
binary binding, run revision, worker count and limits. Both jobs
have the existing 60-minute timeout. Per-case deadline and memory
limits remain those of the original group. The workflow retains
the existing requirement that the geometry matrix succeed before
the aggregate verifies its full inventory. Each alias publishes
its own receipt archive. Include both published member sets in
the same aggregate. A missing shard, mismatched revision or
missing selector still fails the applicable checks. Disjointness
makes repeated cases impossible in the proposed split. A regression
verifies the exact parity slices, their sizes and their disjoint
union before the workflow runs its per-row checks. Each alias
checks that its row slice contains exactly 320 cases. The per-row
negative tests and their error conditions remain required.

The maximum F9 job count increases by one, from 746 to 747.
Per-attempt simulated cases and replays for this group stay at
the original count. Avoiding repetition after the 60-minute limit
is the reason for the extra job. In the complete set of 640
attempt-2 trace files, the split accounts for 240,990,203 and
241,448,760 uncompressed bytes. The approximate 30–32 minute
wall estimate per shard comes from the near-even trace volume
and the 60-minute monolith measurement. Run cost can vary with
the case and runner. Wall time, runner-minute and artifact volume
after this change require measurement on the exact candidate.
The two original attempts are retained in the audit.

## Executable crosswalk and pins

The current development runner `scripts/check_f9_installed.py`
invokes `scripts/check_f9_periodic_reconstruction.py` for the
full group. Add two aliases `periodic-sheared-ssprk3-0` and
`periodic-sheared-ssprk3-1` for the workflow only. Keep the
canonical full-group list for the default all-groups invocation
so it does not visit either alias a second time. Dispatch the
aliases to the original row generator and use the position-modulo
selection before calling the existing per-row runner. The aliases
are additional CLI choices in this development script. The canonical
`GROUPS` list used by `--group all` retains only the original full
groups. The aggregate uses the existing installed artifact names
with the distinct group suffixes and checks the same scientific inventory.
Publish the implementation on the separate
`feat/f09-ci-sheared-partition` branch as a draft stacked on #430.
The active #430 workflow keeps its original head and run.

The independently comparable static group-plan digest is
`af1bfd5e9274b4cf1b815633125c30ddc4b159a2640b6fc79dae4fff9faf8611`.
Build its JSON object with fields `group`, `expected`, and `shards`
in that order. The first value is the original group name and the
second is 640. Insert the alias keys in even-then-odd order.
Each alias value contains `schedules` (counts in first-seen
order) and `cases` (names in the parity slice, in order).
Serialize with `json.dumps(plan, indent=2)` and one final newline.

Attempt artifacts:
- 17569670689, SHA-256 `459bcac2683d137ae321f4a9d55ca663dd74a50e286319ca7c94b2b25017ea28`.
- 17574332566, SHA-256 `942c65a60bacae05c3246692b91b8ccc2809a068a76bb1d52183afa6bc664e71`.

The preconditions on the final candidate still require its own
exact workflow and successful aggregate.

## Acceptance checks

Check the ordered parity slices against the original source list.
Check their disjoint union, the two 320-case sizes, canonical group
list and unique invocation by the workflow. Verify the per-row
runner and downstream coverage checks are unchanged. Require both
jobs and their exact candidate aggregate green. Register the source
proposal, its pin, job times, simulation count, runner-minute,
wall time, artifact bytes and retained coverage for the final
comparison.
