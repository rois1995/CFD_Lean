# F9 spatial-refinement resource profile, revision 3

## Lineage and purpose

The scientific scope is proposal #421 at
`f271122ae9506fe69ee49ac2a81943f84a1570d7`. The source inspection base
is `583d38c078bdb8a6df8b027b332d92423a028d34`, tree
`69d60f9b28ca2ec3299d0107d0dd6054a786ecaf`. The appended table pins the
source files by SHA-256. Changes to an existing protected entry point
require an exact source transition review before production application.

The overlap pilot used the cached EPO executable with SHA-256
`caa88401d3233e1407bdd193b90f535a7808e796fd41286b904a17407d503e8b`.
The EPO WENO trace at 16 by 16 has trace digest
`2368063c9999fd61d643e428dd2df242b24c335f6ff101eb6b`.
Its 4191797 persisted bytes include the trailing LF. Capture took
14.01 s with 130020 KiB process max RSS. Separate replay took 14.33 s
with 155204 KiB process max RSS and 96563200 bytes charged at the
cgroup peak. The same geometry produced 1027480 bytes with first order
and 1679259 with EPO MUSCL.

This amendment addresses only the spatial residual in 2D. The existing
equal-time SSPRK3 controls remain a separate required study. Physical
v1, the usual F9 stage profile and their existing schedules and limits
retain the historical bindings. All scientific thresholds, error
budgets, compiled arithmetic and precision ladders are unchanged.

## Profile and limits

The explicit command `fv2d --case FILE --f9-spatial --output DIR`
selects the bounded-read entry for this profile. Its case must name
`evidence.kind = "f9-spatial-v1"`. It uses the common physical v2
Euler configuration, reconstruction, face, correction, time and scatter
blocks. The ordinary stage command refuses the study profile and
directs callers to its explicit entry. `fv2d --case FILE --f9-verify DIR`
uses a bounded case read before selecting the corresponding report
contract. The study does not apply to a periodic decoder or to fv1d.
An explicit profile command or verification of a parsed study case
identifies the study kind in its refusal report. The historical refusal
records retain their existing kind.

Admit a valid affine quadrilateral chart with at most 128 cells on each
chart axis, at most 16384 volumes, unique face incidences, positive
volumes and the existing geometric closure and per-cell face bound.
Check the total volume count before building the full geometry and
the side counts on the verified chart before any stage. The profile
requires exactly one prescribed positive Forward Euler visit. It uses
the existing FE clocks, state checks, requested and actual correction
fields, and patch evaluation. Both capture and replay write or check
`f9-trace.json` with `kind: "f9-spatial-v1"`, `schema_version: 1` and
the existing `run.steps[0].stages[0]` record. Its trace digest binds the
actual `run` payload. Case, executable and mesh digests stay separate.

Set the new profile's complete persisted report bound to 384 MiB,
including its terminating LF. This bound counts the UTF-8 bytes of
Lean's minified JSON and its terminator. It does not involve archive
compression. The case read bound is a distinct 64 MiB limit. Capture
counts the terminating LF before writing. Replay reads at most its
allowed byte bound plus one sentinel byte and rejects every count over
the allowed bound before parsing. The historical writer's bound is
64 MiB of JSON followed by its one-byte LF. Preserve that file limit,
including the valid maximum-size historical report. The report bound
cannot be raised using pilot data. Archive retained CI receipts with a
compressed artifact and an independently recorded SHA-256. Retain the
run and source identity outside the archive.

For orientation, the measured 4191797-byte case scaled by 64 gives
268275008 bytes (255.85 MiB). The 384 MiB bound leaves roughly 50 percent
size margin for the measured case. This estimate does not assert an
upper bound on the memory used by the JSON trees.

## Measurements and refusal checks

Run capture and replay separately under a hard 3600-second timeout,
`MemoryMax=8192M` and `MemorySwapMax=0`. Store the cgroup
`memory.peak` and GNU time's maximum RSS for each job, along with
elapsed wall time, bytes and artifact digest. After successful 32×32
and 64×64 measurements, project each metric to 128×128 using the larger
of linear growth in cell count and the exponent fitted between the two
measured values. Attempt 128×128 only when both separate jobs project
below 90 percent of the relevant time and memory cap. Record a
resource-blocked result if that allocation check fails. A failed
128 run leaves the finest-three fit and the 2D witness open. It cannot
be replaced by another grid level. Limits and observation rules remain
fixed for all attempted runs in this family.

The 16×16 overlap uses otherwise byte-identical physical inputs after
changing evidence kind. Compare the complete decoded execution payloads
after excluding the two case digests, including states, face and stage
words, local times, effective correction factors and diagnostics.
Use the same compiled executable for the overlap pair. Independently
check high-order transfer activity and convergence from the actual
performed visit after obtaining the spatial receipts.

Check explicit refusal for each of the following controls.

- Zero steps, one SSPRK3 step and CFL-fixed or adaptive time scheduling.
- fv1d selection, a periodic case, and the study kind on the ordinary
  historical-sized stage entry.
- A 129×127 affine chart with exactly representable cell geometry and
  16383 volumes. The axis bound alone must refuse it.
- Exactly 16385 volume records, rejected by the total bound before
  geometry materialization. A duplicate face and a displaced vertex
  on a 32×32 chart must be rejected independently.
- Any physical v1 or original f9-stage-v1 case above its historical
  256-cell bound.
- A case file of 64 MiB plus one byte, and a study report of 384 MiB
  plus one byte. The size gate must refuse both. A sparse trace of
  exactly 402653184 bytes must pass the study replay size gate, and
  one of exactly 67108865 bytes must pass the old F9 replay size gate.
  Use malformed trailing content in the at-limit tests so each replay
  fails later with a reason other than report-limit. This test passes
  only the byte gate and does not qualify the contents.
- With an injected small report cap and the same production byte
  predicate, capture accepts minified JSON of cap minus one byte and
  rejects minified JSON of cap bytes. The one terminating LF is counted
  in both cases for the study selector.
- Replay with the other report kind in both directions. Use a valid
  report filename and correct input dimension so the kind check is
  reached. Replay with a changed binary identity, a semantically
  equivalent changed case byte, or a changed transfer with its digest
  recomputed. The relevant replay guard must reject each mutation.

## Bound source files

These digests pin the unchanged starting modules and their limit sites.
The implementation review identifies exact successors in the active
source tree and checks the old entry projections and installed controls.

- `FV2Main.lean` · `82c55fe4b600e030dafc9359ba002eb9249397d006175ef712ddfad95f85922b`
- `CFDLean/Exec/FV/Contracts/EulerHO/Driver.lean` · `5e0cbf5b8d9265a7623a49a59b5a3a272c5198b6b6c7b115fbacb673d92b0871`
- `CFDLean/Exec/FV/Contracts/EulerHO/Options.lean` · `4bb35611d671af2c8866be0d054889ff21e168cdcde2c50a73e6560f31b16400`
- `CFDLean/Exec/FV/Contracts/EulerHO/PhysicalRun.lean` · `5cc86128f2ebabc70faf6dcb53a145f3328235728e1e948a6f57a71176312495`
- `CFDLean/Exec/FV/Contracts/EulerBoundary/PhysicalCase.lean` · `f50b09dfcb919aae9654dee90ca84716ec51fa3399dfa8a27f1612a0a1864c2e`
- `CFDLean/Exec/FV/Contracts/EulerBoundary/RunReport.lean` · `a5f6e17f8761ead79f6ea7cc55039b7d6e46d81bf186cfbfa3b4147421ad8ff4`
- `CFDLean/Exec/FV/Contracts/EulerBoundary/Driver.lean` · `a5a18ebe2a47668e27246ab89067a57d1f8df213f23c5c2e502c40b8e4d59594`
- `CFDLean/Exec/FV/AffineChart.lean` · `62106bf67de00449a838a54d1a11d49c580c08e8012b18302a9db14e49e91595`
