# Qualified finite-volume release and private installation

Freeze the engineering and evidence contract for a reproducible native
release bundle, authenticated installation and release promotion. The
source baseline is `a10dc3edd57fed1deb9138c158a8bb9e4f41c98d` on
`develop`. The current public source release is v0.3.0. The proposed
version for the backward-compatible new capability is v0.4.0.

This contract preserves the reviewed FP3 executable trust boundary and
incorporates the accepted higher-order and multidimensional certificates
at their recorded scopes. The package associates native executables
with proof and replay evidence. Its installation boundary is separate
from the Lean checkers. See the [result map](CONTRACTS-FV-QUALIFIED-RELEASE-results.json),
[FP3 acceptance](../reviews/CONTRACTS/FP3-RUN-Acceptance.md),
[HO64 contract](CONTRACTS-HO-BINARY64-proposal.md),
[MD64 contract](CONTRACTS-FV-MULTIDIMENSIONAL-proposal.md) and
[run format](../docs/guides/run-output.md).

## Principles compliance

The existing block execution, arithmetic, discrete proof, invariant
domain and entropy layers supply their accepted results. Package code
operates at the provenance and installation boundary. Its evidence
identifies the exact machine method, checker, runtime and preserved
scope. The packaged binary, the local qualification file, the signed
distribution manifest and the external security configuration have
distinct trust roles. Apply [principle 1](../roadmap/PRINCIPLES.md#1-the-trusted-object-is-the-formal-statement-and-checked-proof)
and the [run provenance sequencing](../roadmap/SEQUENCING.md#14-run-provenance-output-and-deterministic-reference-mode).
The contract adds artifact validation, signing verification and
transactional installation around the existing execution layers.

## Claims and hypotheses

### QUAL-PACK

One versioned release manifest binds the version, exact source commit
and tree, annotated tag when present, Linux target, toolchain and
dependency pins, native environment, binary digests, scientific verdict
references, data and proof receipts, build logs and replay files. The
released package contains `fv1d`, `fv2d` and the MD64 replay
executables. It includes observed host evidence for FP3, both HO64
reconstructions, and the nine MD64 method and geometry combinations.
Record each route with its actual binary digest, proof binding, replay
path and replay digest. The exact C5 entropy evidence and the existing
capability context are provenance inputs with their declared scope.

Assembly is byte-reproducible for the same verified input bytes,
version and validity interval. Fix JSON member ordering, archive
ordering, modes, owner IDs and compression metadata. Record the input
hashes and capture the Linux target and environment used to build the
native executables. Rebuilding for qualification requires the matching
toolchain and runtime. Independently regenerated logs, wall-clock
measurements and provenance are compared within their own evidence
scope. The package labels draft, tagged and authenticated stages
explicitly. A genuine release package has an actual annotated tag on
the exact verified main merge. A draft can exercise the packaging
pipeline with a concrete candidate revision.

### QUAL-PAIR

Reuse the existing FP3 native replay, arithmetic and toolchain checks.
Package the exact FP3 qualification JSON bytes used by that replay for
the packaged `fv1d` digest. Preserve the existing schema, scientific
revision, compiler and runtime digest fields, checker theorem, method
and target. Install the authenticated approved record at
`/usr/share/cfdlean/fp3-qualified/<sha256>.json`. Its binary, record
digest and method must match the signed manifest. Reject substitution
of an FP2 record or any record from another FV method, executable or
scientific revision.

HO64 and MD64 carry method-specific replay evidence with their own
checker and binary bindings. Their records describe the verification
paths already implemented. Their installation creates no auxiliary
runtime authority for FP3, and FP3 authority grants no qualification to
another method. Preserve the previously accepted p80 and ordinary
solver outputs. Any numerical scope extension requires its own
independent scientific contract.

### QUAL-AUTH

Verify a detached signature over the exact manifest bytes before
trusting any signed member digest. Use OpenSSH SSHSIG verification
with the fixed `cfdlean-qualified-release-v1` signature namespace,
operator-supplied principal and administrator-provisioned allowed
signers trust anchor. The trust anchor comes through the authorized
distribution authority and lives outside the candidate package. Support
a separately supplied revocation list. The trusted system clock checks
the signed UTC validity interval, including expiration. Trust requires
an administrator-controlled installation root and trust configuration
and a supported OpenSSH verifier. The signing key and private delivery
channel belong to the distribution authority.

Validate signed member identities and file types in a staging area.
Place the digest-named FP3 record before atomically switching the
active executable generation. Retain the previous verified generation
and its digest-addressed record for rollback. Serialize installers
to the same root. Rollback rechecks the previous signature, validity
and member pairing under the current authority policy. A failed
verification leaves the active executable generation in place.
Support a staging root for Linux installation tests. Test credentials
are ephemeral and isolated within those tests. Detect missing inputs,
tampering, wrong trust anchor, expired manifest, swapped records,
mismatched digest and attempts to activate a partial package before
selection.

### QUAL-DOC

Document provider and consumer trust boundaries, exact commands,
compatibility, clean installation, upgrade and rollback. Preserve
the FP3 external-authority boundary and the distinct HO64 and MD64
scope, record their acceptance IDs, and update the status and
capability surfaces along with the release runbook. Include reproducible
positive and refused binary runs against the installed selection.

### QUAL-RELEASE

Obtain independent workstream acceptance and green exact CI before
merging the implementation to develop. Obtain a separate independent
acceptance of the actual develop-to-main candidate and pass all
existing release gates. Preserve an ordinary merge, annotate its exact
main revision, and reconcile main back into develop with the normal
review and CI requirements.

Build and replay the final package from the annotated revision in
private staging. Verify its exact digests and obtain a fresh review
of that actual package. Authorized signature and private transfer
require the existing distribution authority and approved channel.
A clean installation must consume the delivered package and exercise
the certified path and a refused pairing. Source promotion, local
package review and operational distribution are individually recorded.
When the authority or private channel is unavailable, the operational
stage remains open after every reachable verification and promotion.

## Executable crosswalk and pins

| Endpoint | Binding |
| --- | --- |
| `fv1d --case FILE --guarantees FILE` | `a-priori` SSPRK3 uses the existing native FP3 selector and accepted theorem. |
| `fv1d --case FILE` with HO64 request | Existing runtime report validates method scope and discrepancy. |
| `fv1d` and `fv2d` with `--md64-trace` | Existing native six-slot capture and route-specific Lean prefix checkers. |
| Reproducible package and installation commands | Manifest, detached signature, verified payload and external authority configuration. |

The FP3 external record lookup and executable scientific revision pin
follow [the accepted native source](../CFDLean/Exec/FV/Contracts/APrioriNative.lean).
The existing [FP3 native replay](../benchmarks/ReviewCases/fp3_run_native_replay.py),
[HO64 native replay](../benchmarks/ReviewCases/high_order_binary64_native_replay.py)
and [MD64 replays](../docs/guides/md64.md) provide the data. Source and
theorem pins are inherited from their acceptance records. The package
contract has engineering checks and introduces no theorem declarations.

## Acceptance checks

Two assemblies of the same captured bytes produce equal archive
digests. Verify executable and replay identity, record provenance,
complete method coverage and source and scientific revision bindings.
Check draft versus tag identity and fail on missing mandatory evidence.
Exercise the real native replay targets in hosted CI and preserve their
older independent and release workflows. Perform Linux install, repeat
install, upgrade, rollback and error paths with an isolated trust
anchor and current clock. Include missing, modified, expired, wrong
namespace, wrong authority, wrong executable or record digest, swapped
record and unsafe archive members. An interrupted or refused update
preserves the prior active selection. Confirm the exact FP3 solver
accepts with the approved paired record and refuses without it.
Verify the proof and replay guidance against tested commands and acquire
the required independent verdicts for the final candidate and tagged
package.
