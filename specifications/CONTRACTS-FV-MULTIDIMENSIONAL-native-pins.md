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
allows MD64 to observe those paths and run its on-demand checkers. The case-only interface gains optional
output overrides `--md64-trace FILE` for full stage records and
`--md64-timesteps FILE` for accepted time words and endpoint states.
Supplying both or repeating a flag exits with status 1 before opening a
trace. An out-of-scope opt-in request exits with status 1 and
`md64: unsupported-route`.

| Source | Permitted successor |
| --- | --- |
| `FV1DUnifiedDriver.lean` | Expose the common native stage observer and its equality witness, preserving the existing selector, transfer and time policy. |
| `FVMain.lean` | Register the two mutually exclusive recording flags, restrict them to the frozen line qualification scope, and connect optional trajectory or timestep recording to the accepted steps of ordinary plain Euler 1D. With no flag the callback and candidate guarantee selection retain their previous behavior. |
| `FV2Main.lean` | The same optional recording on periodic Cartesian Burgers and plain periodic Cartesian Euler, including the native prepared WENO operation. The recorder consumes the actual accepted native steps. Exact FE and SSPRK3 equality witnesses connect any exposure of the existing arithmetic to the observation. |
| `lakefile.toml` | Append named benchmark executables for the three MD64 replay checkers without editing any preceding byte or changing any default target. |

## Exact historical projections

The source-to-ledger mapping in `scripts/verify.py` is:

| Source path | Verifier constant | Stages permitted to update the pin |
| --- | --- | --- |
| `FV1DUnifiedDriver.lean` | `MD64_FV1D_DRIVER_PIN` | A or B |
| `FVMain.lean` | `MD64_FV1D_ENTRY_PIN` | B or D |
| `FV2Main.lean` | `MD64_FV2D_ENTRY_PIN` | A, C or D |

Each constant has at most one digest/commit pair. Replace the pair only in
the component PR that created the successor blob. Validate that the commit
is an ancestor of the candidate and the SHA-256 matches exactly the blob
at that commit and path. Its active successor projects to exactly
`git_blob(cdb77305a63c9221f4708a3e59f3194253ca7d6a, path)`. Apply this
projection before the older adapters at every site that historically reads
these paths. A later revert to a formerly pinned intermediate successor
must fail the current pair check. Each edited driver must have exactly one
pinned successor in the final tree. Directly inspect the active changes
against `cdb77305` and keep the historical E1E/FP2/HO64 selectors,
`checkSharedEuler`, `checkDirectMuscl` and its import, and the
`euler_interval_trajectory_certification` key. The frozen scopes for these
paths retain their qualification and replay gates. Only the independent
cumulative **ACCEPT** on B/H/T accepts the final successor pins.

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

The existing extraction permission in the MD64 freeze applies to
`CartesianWeno.lean`: expose raw side points and selection, exact ordered
transfer/rate folds and their equality witnesses. Retain the native
`faceSamples` selection, `integrate`, `faceRate` arithmetic order and
the accepted revision's archived bytes. Replay old WENO cases and check
the actual prepared and direct traces and result equality on the candidate.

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
- Build `fv1d` and `fv2d` at v0.3.0
  (`4d17caac6b913ad27d4f5ec26f5c707cde8551db`) and at the immediate MD64
  source baseline `cdb77305a63c9221f4708a3e59f3194253ca7d6a`. Compare
  both to the candidate with the same toolchain. Assign the 42 fixed
  `cases/*.json` files in the table below to their drivers. Invoke each
  with `CFDLEAN_REVISION=4d17caac6b913ad27d4f5ec26f5c707cde8551db`,
  `--case <file> --dump --snapshot-every 1 --output <scratch>/output` and
  `--cells 16` only for `burgers2d-shock-sheared-bj.json`. Remove the
  output directory between invocations. Compare exit status, stdout,
  stderr and all output files exactly. In certificate controls the only
  comparison normalization is each verified `executable_sha256` manifest
  value, matched first with the actual emitting executable's digest.
  Verify pinned ordinary WENO fixtures with the same invocation, adding
  `--cells 8` and using the identical bytes for both builds and candidate.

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

## Fixed replay routing

| Release case filename | Driver |
| --- | --- |
| `advection-sine.json` | `fv1d` |
| `advection2d-sine-cosine-bj.json` | `fv2d` |
| `advection2d-sine-cosine-fe.json` | `fv2d` |
| `advection2d-sine-cosine-muscl.json` | `fv2d` |
| `advection2d-sine-cosine-sheared-bj.json` | `fv2d` |
| `advection2d-sine-cosine-sheared-fe.json` | `fv2d` |
| `advection2d-sine-cosine-sheared-muscl.json` | `fv2d` |
| `advection2d-sine-cosine-sheared.json` | `fv2d` |
| `advection2d-sine-cosine.json` | `fv2d` |
| `burgers-sine-characteristics.json` | `fv1d` |
| `burgers-sine-e1.json` | `fv1d` |
| `burgers-sine-e1s.json` | `fv1d` |
| `burgers-sine-first-order-short.json` | `fv1d` |
| `burgers-sine-minmod-smoke.json` | `fv1d` |
| `burgers-sine-minmod.json` | `fv1d` |
| `burgers-sine-unlimited-fixed.json` | `fv1d` |
| `burgers-sine-unlimited-time.json` | `fv1d` |
| `burgers-sine-unlimited.json` | `fv1d` |
| `burgers-sine-vanleer-smoke.json` | `fv1d` |
| `burgers-sine-zero.json` | `fv1d` |
| `burgers-sine.json` | `fv1d` |
| `burgers-square-wave.json` | `fv1d` |
| `burgers2d-shock-sheared-bj.json` | `fv2d` |
| `burgers2d-sine-bj.json` | `fv2d` |
| `burgers2d-sine-muscl.json` | `fv2d` |
| `burgers2d-sine-sheared-bj.json` | `fv2d` |
| `burgers2d-sine-sheared-muscl.json` | `fv2d` |
| `burgers2d-sine-sheared.json` | `fv2d` |
| `burgers2d-sine.json` | `fv2d` |
| `euler-density-wave-vanleer.json` | `fv1d` |
| `euler-density-wave.json` | `fv1d` |
| `euler-periodic-shock-tube.json` | `fv1d` |
| `euler-shock-tube-adaptive.json` | `fv1d` |
| `euler2d-density-wave.json` | `fv2d` |
| `fixed-euler-grid16.json` | `fv2d` |
| `fixed-euler-patch.json` | `fv2d` |
| `fixed-euler-triangles.json` | `fv2d` |
| `fixed-scalar-patch.json` | `fv2d` |
| `fixed-scalar-triangles.json` | `fv2d` |
| `hll-burgers-indexed-triangles.json` | `fv2d` |
| `hll-burgers-line.json` | `fv1d` |
| `hll-burgers-periodic-grid.json` | `fv2d` |

## Fixed WENO replay cases

Use the named release case, replace `scheme` with
`{"reconstruction": "weno-js5", "weno_epsilon": 9.5367431640625e-07}`
and `time` with
`{"integrator": "ssprk3", "policy": "fixed", "cfl": 0.015625, "cfl_max": 0.5, "final_time": 0.00390625}`.
Serialize with Python's default `json.dumps` in original key order, one
final LF, and require the following SHA-256 values before invocation.

| Release input | Driver | WENO case SHA-256 |
| --- | --- | --- |
| `burgers-sine.json` | `fv1d` | `8895529eeff13d5694f6f2de9badab807e9dbebdbfe94f57125ab20bc25fbec0` |
| `euler-density-wave.json` | `fv1d` | `13d6f552c3ebe356e9eca57a51a2f62b99a0c205a52d38c06e9410979cc2b9c4` |
| `burgers2d-sine.json` | `fv2d` | `d74ecf5c5c770235bf2b5ff69efc40b84b35b567d7eede72038aa1dfe42648cc` |
| `euler2d-density-wave.json` | `fv2d` | `674c6d3b674e029ae664908bf3d75861e03b5e74f80701babc74b7593d359e7d` |

## BLK trusted input compatibility

The historical BLK comparator manifest pins whole source files in addition
to its statements, trusted import closure and bindings. The MD64 extractive
changes below need a source transition in this specific historical check.
The archived BLK manifest and all of its source digests remain fixed.

| Module | Permitted stage snapshot | Active source commit | Git blob | SHA-256 |
| --- | --- | --- | --- | --- |
| `CFDLean.Exec.FV.CartesianWeno` | A or B | `9e729be778e8f4cc1946296d23f1a8d240ae7150` | `7f69d29ab745db9cec488160df33b24f4252bda8` | `de6476bc552cff2bf0d85b986b52689bd418e3b0d57390e3cb57de818765ed9a` |
| `CFDLean.Exec.FV.CartesianWeno` | C or D | `2edcf246fcc4b85fc16a8bd3d3588754b155696a` | `013c9e174fc6f878b5090f9dcb200399e2c5ab62` | `d6fa843c9a81aeef2f1d34ce46ed9d16d038722172d6ba96954705c410b9cdbc` |
| `CFDLean.Exec.FV.Indexed2D` | C or D | `2edcf246fcc4b85fc16a8bd3d3588754b155696a` | `e5e527f69376d02f1ce2cee9632a205667ae63aa` | `1d5d568bd8446c335b286b7fffcb60624956c14ab7c18dee10817e222c9ce017` |
| `CFDLean.Exec.FV.Contracts.Blocks.Instances.Euler2D` | B, C or D | `c02f2b6b9a8238ac101d996643052a00de15ffda` | `ead03b817c503724441080f016bf39dfabd94954` | `ce3dc712c99dcf37b8b2a44f117bd3e80f4f7d84b7db0cb5e3d4ea722f2c2505` |

- `CartesianWeno` exposes the existing raw normal and transverse
  components, the side-wide selection, face transfer and the ordered rate
  fold. Keep the existing public operations and prove the same selection,
  rate and advance for the exact prepared path. Legacy WENO bytes and the
  guarded native replay cover the executable path.
- `Indexed2D` adds a theorem stating that equal incident owners determine
  the same ordered cell incidence row. Its definitions remain byte-identical.
- `Blocks.Instances.Euler2D` adds an internal-energy alias and proof-only
  facts for its concavity, positive domain and equality to pressure divided
  by the positive thermodynamic factor. Its prior definitions and proofs
  remain byte-identical.

At each component head, only the rows for its stage may be selected. For a
selected row require that its source commit is an ancestor of the candidate
and that the effective live file equals its listed blob and SHA-256.
For the historical manifest check project only that exact file to
`git_blob(cdb77305a63c9221f4708a3e59f3194253ca7d6a, path)`. Require
`imported_modules(active) == imported_modules(baseline)` as an ordered
list before projection.
The old manifest must still accept the baseline blob and exact closure.
An unlisted digest or a one-byte mutation is refused. New MD64
comparators and the three historical BLK comparators compile the active
sources, verify the original statements under the same axioms, and run in
the exact final candidate CI. A previous stage digest no longer qualifies
after replacing that stage's active row.
