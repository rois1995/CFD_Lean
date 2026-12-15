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

In an old source check, a driver successor projects to the exact baseline
blob only for the enumerated SHA-256 digests of the reviewed stage
snapshots. The old source check then follows its existing historical
crosswalk. The Lake projection accepts only the byte-identical baseline
followed by the applicable prefix of the three exact appended target
records. It rejects every other byte change. The active files remain inputs
to the new builds, controls and kernel inventory.

The historical reconstruction, BLK-HO MUSCL theorem source and periodic
compatibility module are byte-identical to the source baseline.
Any new source touched outside the successor scope must continue to pass
the existing source and statement pins. An additional historical successor
requires its own independent review.

## Required checks

- Preserve native selection, evaluation order, and existing output with no
  capture flag. Observational capture from an accepted step is checked
  against an exact replay of its slot values and final native words.
- Replay v0.3.0 graded, sheared, indexed and other sample cases by comparing
  output file bytes and both console streams under a fixed source revision.
  Recheck the historical p80 Euler certificate alongside these cases,
  validating each embedded executable identity before comparison.
- A one-byte change in any successor source must bypass no historical
  source pin. Check the original and new paths in Integration CI. Keep all
  affected historical comparators and native certificate replays required.
- The independent cumulative decision must inspect the exact successor
  digests and evidence on the final candidate tree. This amendment cannot
  stand in for the cumulative implementation decision.
