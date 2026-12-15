# MD64 amendment for historical native source pins

This amendment belongs to the independently frozen MD64 workstream,
reviewed at `64524786682efd8a28818b32fc800f47ac5dbb38`. Its source baseline
is `cdb77305a63c9221f4708a3e59f3194253ca7d6a`. The MD64 proposal and all
previous mandatory statements, archived source, raw type pins, numeric
budgets and failure criteria retain their exact reviewed bytes.

The actual `fv1d` and `fv2d` paths must supply the observed states,
branches, timesteps and provenance required by the frozen workstream.
Some pre-existing source ledgers bind the driver file as a whole and the
Lake target file as a compilation input. The following successor scope
allows MD64 to observe those paths and run its on-demand checkers.

| Source | Permitted successor |
| --- | --- |
| `FV1DUnifiedDriver.lean` | Expose the common native stage observer and its equality witness, preserving the existing selector, transfer and time policy. |
| `FVMain.lean` | Register the two mutually exclusive recording flags, restrict them to the frozen line qualification scope, and connect optional trajectory or timestep recording to the accepted steps of ordinary plain Euler 1D. With no flag the callback and candidate guarantee selection retain their previous behavior. |
| `FV2Main.lean` | The same optional recording on periodic Cartesian Burgers and plain periodic Cartesian Euler, including the native prepared WENO operation. The recorder consumes the actual accepted native steps. Exact FE and SSPRK3 equality witnesses connect any exposure of the existing arithmetic to the observation. |
| `lakefile.toml` | Append named benchmark executables for the three MD64 replay checkers without editing any preceding byte or changing any default target. |

## Exact historical projections

The driver ledgers in `scripts/verify.py` are named `MD64_FV1D_DRIVER_PINS`,
`MD64_FV1D_ENTRY_PINS` and `MD64_FV2D_ENTRY_PINS`, respectively. Each pair is
the SHA-256 digest and originating source commit of an exact successor
blob. Add a pair only in the component PR that created the blob and verify
it against that Git commit before projecting. Apply the projection before
the older historical adapters and only to the specifically named path.
Archived driver and build blobs remain immutable. A successful old pin
check or component CI cannot accept these successor digests. Only the
independent cumulative **ACCEPT** on B/H/T accepts the complete set of
digests and their source changes.

The Lake projection requires this exact record format in UTF-8 bytes,
shown as escaped literal line endings:
`\n[[lean_exe]]\nname = "<name>"\nsrcDir = "benchmarks"\nroot = "<root>"\n`.

| Append order | Name | Root |
| --- | --- | --- |
| 1 | `md64BurgersReplay` | `MD64BurgersReplay` |
| 2 | `md64EulerLineReplay` | `MD64EulerLineReplay` |
| 3 | `md64EulerCartesianReplay` | `MD64EulerCartesianReplay` |

The accepted Lake bytes are the byte-identical baseline followed by zero,
one, two or three **whole** records in table order. A truncated record, an
extra byte or a change to any baseline byte is refused. Active files are
used in the candidate builds, tests, and source inventory.

These older sources must match the specified source baseline byte for byte:
`CFDLean/Exec/FV/Reconstruction2D.lean`,
`CFDLean/Exec/FV/Contracts/Blocks/HO/MUSCL.lean` and
`CFDLean/Exec/FV/Periodic2DCompatibility.lean`.
All other source and statement pins remain in force. Any necessary
additional historical successor requires its own independent review.

## Required checks

- Preserve native selection, evaluation order, and existing output with no
  capture flag. Observational capture from an accepted step is checked
  against an exact replay of its slot values and final native words.
- Build the historical `fv1d` and `fv2d` from v0.3.0
  (`4d17caac6b913ad27d4f5ec26f5c707cde8551db`). Replay every case file under
  that revision's `cases/` accepted by either executable. Compare exit
  status, stdout, stderr and output file bytes with a fixed revision
  variable and otherwise identical calls. Use the existing 16-cell
  regression setting for the sheared Burgers shock. Also compare the
  fixed 8-cell WENO Burgers and Euler waves in each dimension.
- Test the new selector on a sheared Cartesian mesh, an indexed mesh and
  a graded line mesh. Each ordinary native case must run in the output
  comparison. Each opt-in request must refuse without writing a trace.
  Run the typed and mutated-trace refusal registry in MD64 check 2.
- Validate the executable digest embedded by p80 E1E and the E1, E1S and
  E1I native controls against the actual historical or candidate executable
  that emitted each record before comparing the other fields. Preserve
  every accepted FP2 and FP3 archived source, binary-pin and certificate
  identity. The existing certificate and FP workflows check these
  historical pins, their replayed native output and the candidate route
  and provenance under their existing qualification rules. Never replace
  an old recorded executable digest with a new one. MD64 output is a
  separate opt-in record with its own solver, case and trace digests.
- A one-byte change in any successor source must bypass no historical
  source pin. Check the original and new paths in Integration CI. Keep all
  affected historical comparators and native certificate replays required.
- The independent cumulative decision must inspect the exact successor
  digests and evidence on the final candidate tree. This amendment cannot
  stand in for the cumulative implementation decision.
