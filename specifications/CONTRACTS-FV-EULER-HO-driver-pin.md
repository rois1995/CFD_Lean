# F9 compiled entry transition

The F9 scientific proposal is frozen at `f271122ae9506fe69ee49ac2a81943f84a1570d7`.
The accepted live FV entry predecessors are from develop at
`613ff99af464d836fc80233e1d79e3c9beba3ca9`. This narrow transition
includes only the exact preview with SHA-256 `1e75cf2b740e3a12275b660eddf34b8d568e7f92a76489984145e6d7a3554924`.

| Path | Predecessor SHA-256 | Successor SHA-256 |
| --- | --- | --- |
| `FVMain.lean` | `12ef183f8cb92789b35790dac9c55f7f11255a6354ad7dfc2f83890606acacc7` | `da3cc223aa5a608e03b3a39449f721321dbf90bc34e8b56878b765852505e032` |
| `FV2Main.lean` | `d6c26f750f8f541586e1eac45fb63dbab897cc402215b445132974ce149ed754` | `82c55fe4b600e030dafc9359ba002eb9249397d006175ef712ddfad95f85922b` |

The F9 owner-only and periodic routes reuse case bytes, output parsing
and the existing conflict guard in both installed entry points. The
pure top-level selector routes before F7 and F8. It returns false for
invalid JSON. For valid JSON it selects F9 if and only if at least one of
these is true:

- `evidence` is a JSON object, including an unknown or missing `kind`.
- The key `scheme.correction` is present, including an invalid or null value.
- `boundary_condition.kind` is exactly `"euler-physical-v2"`.

The historical F8 `evidence` strings and `measurement` do not select F9
by themselves. Route tests exercise the historical `"empirical"` string
from both installed drivers, the `"certified"` string, the only applicable
historical measurement window, an invalid F9 object and an invalid or
null correction.
The F9 driver must reject legacy physical v1 with F9 options explicitly,
likewise a v2 physical case without explicit F9 stage evidence.
Its exact selector, return codes, detailed reporting, and numerical
dispatch are covered by the frozen scientific proposal and cumulative review.

The new replay flag is routed only to the F9 command, before the existing
CLI dispatch. The F9 command rejects mixed options and accepts the two
normal orders of the case and replay arguments. Preserve the F8 branch,
F7 mode selection, legacy defaults and their error behavior. Preserve
production arithmetic and statements for every legacy route. The
new parser owns full option validation; the entry selector is routing
only and never supplies scientific defaults or determines eligibility.

Validate the default, F7 and F8 native routes in both executables.
Distinguish v1, v2 with and without F9 stage evidence, F9 periodic cases,
mixed CLI options, and replay using a wrong binary. Treat an F9 selection
with unsupported applicable functionality as failing the installed gate
until that functionality is implemented. No unrequested route change.

Independently verify the exact live successor blobs and SHA-256, the
frozen transition scope, the source commit's ancestry, and the archived
predecessor blobs and SHA-256. Only when they match project to the
predecessor bytes for the historical F8, F7, F6, MD64 and prior checks.
Do not change any old pin value or test baseline.

## Affected verification consumers

The new projection precedes `f8_pre_native` at all three call sites
in `scripts/verify.py`: the normal `read_source`, the raw-byte check in
`check_f8_native_source_pins`, and the raw-byte check in
`check_f7_native_source_pins`. Use a common live-source entry for these
callers so the live validation cannot be omitted from one of them.
Recompute the assembly and consumer checks for both executables and
run the existing pinned native source checks. Record the scope and
independent decision in the repository. Regenerate the active entries
for `FVMain.lean` and `FV2Main.lean` in `evidence/SHA256SUMS` from the
CI artifact. Negative mutations cover stale live predecessor bytes,
altered live successor files and source ancestry. The legacy F8/F7/F6/
MD64 and downstream evidence keep their accepted identities.
