# Working precision for the WENO-JS5 binary64 enclosure

This amendment changes the WENO precision in
[HO64-RUN and HO64-WENO](CONTRACTS-HO-BINARY64-proposal.md), independently
frozen at `08cff0603fcb42ee0ede62f4126808ab142ef675`. The weighted norm,
case set, exact-real reference, requested budgets and acceptance controls
retain their frozen values. The workstream base is
`4f9b0391bd5a4ec30bbd7c8da9cc2fbe4c0dbcf2` on `develop`.
[Standing authorization](../reviews/Standing_Authorization.md) applies after
an independent freeze of this amendment.

## Observation and hypothesis

The development executable at the WENO proof stage was evaluated through an
isolated method-specific fixture qualification with both methods at 96 bits.
For WENO-JS5 on the smooth eight-cell fixture, the checker refused for
`width-budget` at prefix 3, output slot 4 (FE3). The solver completed and the
other method passed the native replay. The ordinary interval interpretation
loses correlation between candidate values, nonlinear weights and their
normalization. A larger fixed outward precision may give narrower point-origin
trajectory enclosures despite the propagation of interval dependency. The
observed refusal does not establish a lower bound on the rounding error or on
the mathematical discretization error. The [refusal manifest](CONTRACTS-HO-BINARY64-weno-p96-refusal.json)
records the exact failing location and the completed native run. The private
review materials retain the executable digest and development activation patch.

## Amended claim and boundaries

Keep `burgers-high-order-weighted-l1` and its four request fields. Require
`precision: 96` for van Leer MUSCL and `precision: 1024` for WENO-JS5. The
chosen value is fixed per method and is also recorded in the issued result.
The WENO interpreter uses the existing precision-polymorphic outward dyadic
operations with a 1024-bit fractional grid. Initialize from the exact decoded
words and preserve each successive interval from the preceding real stage.
The machinery retains the shared stencil, width access, regularization,
normalization, transfer, update order and SSPRK3 tableau. Runtime guards and
endpoint bounds remain active. Require the exact supported precision before
collecting a trace. No retry with a different precision or recalculation using
observed states as reference centers is part of the certificate.

Reuse the existing limits of 64 cells, 128 requested steps and endpoint
magnitude `2^1024`. Limit the numerator magnitude and positive denominator
of each high-order budget to fewer than 4097 bits, independently of method.
This covers the exact boundary-control budgets of both paths. At capacity,
the interval replay evaluates at most 384 FE instructions, 256 blends and
49,152 WENO edge evaluations. An upper estimate of 200 rounded primitives
per edge, plus the per-cell transfers, updates, blends and summary, gives
fewer than 12 million rounded arithmetic operations. Arithmetic is on finite
rationals. The 1024-bit fractional grid and endpoint magnitude cap restrict
stored endpoint integers to at most 2049 bits. The expression evaluator and
the fixed JSON schema bound overhead per stage. The estimates exclude case
parsing and the initial executable digest. The output contains at most
40,960 stage-cell enclosure pairs. A worst-case rational endpoint takes up
to about 930 decimal characters, so the pairs use about 76 MiB before words,
keys and provenance. The native replay must measure whole-run peak resident
memory and the actual manifest bytes alongside elapsed time and the reported
per-grid bounds.

A trace can still be refused for any existing checker condition, including
these quantitative limits. The positive controls must still complete with
width and weighted discrepancy at most `2^-38`.
The same 1024-bit path is used for the WENO denominator control, all positive
cases, the independent comparison and the evidence compiled under the WENO
qualification. MUSCL remains at 96 bits, including the subnormal-guard refusal.
The previously accepted precision-80 MUSCL route retains its original scope.

## Checks and acceptance

Require the original smooth and extrema fixtures on 8, 16 and 32 meshes, common
final time, at least four saved steps on every positive case, the earlier
quantitative bounds, independent outward comparison at 160 bits, exact
fractions for the small oracle, fully ordered exact word replay and all frozen
failure controls. If the independent comparison at 160 bits is inconclusive,
repeat only the independent oracle at 320 bits. A soundness failure is still
a failing control.
Record wall time, interval width and weighted error bounds per grid using the
actual new WENO working precision. The bound could still be too wide. In that
case leave the workstream open and review the result against the unchanged
thresholds. Exercise a qualified WENO request at 96 bits and a qualified MUSCL
request at 1024 bits. Each must refuse `invalid-parameters` at prefix zero.
Also request a zero width budget on the qualified smooth WENO case. Require a
`width-budget` refusal at prefix 1, output slot 1.

## Statement and source bindings

Keep the original declaration names. The method parameter now determines the
precision through `StageBackend`, `CheckedStep`, `CheckedTrace`, `RunEvidence`
and the serializable slot data. The reference equality and the generic
`muscl_stage_cover` and `weno_stage_cover` statements retain their meanings.
`CheckedTrace.final_cover` and the `prefix_cover` bridge change their exact
bindings. `muscl_record_sound` and `weno_record_sound` both use the updated
checked trace type, and their transitive statement definitions change. Record
the exact new types and bindings in the result map and kernel audit. Re-pin
both native variants to the earlier commit that first supplies their final
checked theorem and comparator statement. Rebuild both qualifications and
rerun both native replays. The MUSCL arithmetic, thresholds and precision,
and the previously accepted precision-80 path, retain their original scope.

The native binary digest continues to use the running Linux process image.
The implementation invokes the system SHA-256 utility by its administrator-
controlled absolute path, instead of resolving that command through the user
environment. Apply the original checklist against copied kernels and the
independent final acceptance to the complete workstream.
