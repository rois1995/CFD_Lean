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
the mathematical discretization error.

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

Reuse the existing bounds on cells, requested steps and endpoints to limit
work at the fixed precision. A trace can still be refused for any existing
checker condition, including these quantitative limits. The positive controls
must still complete with width and weighted discrepancy at most `2^-38`.
The same 1024-bit path is used for the WENO denominator control, all positive
cases, the independent comparison and the evidence compiled under the WENO
qualification. MUSCL remains at 96 bits, including the subnormal-guard refusal.
The previously accepted precision-80 MUSCL route retains its original scope.

## Checks and acceptance

Require the original smooth and extrema fixtures on 8, 16 and 32 meshes, common
final time, at least four saved steps on every positive case, the earlier
quantitative bounds, independent 160-bit comparison, exact fractions for the
small oracle, fully ordered exact word replay and all frozen failure controls.
Record wall time, interval width and weighted error bounds per grid using the
actual new WENO working precision. The bound could still be too wide. In that
case leave the workstream open and review the result against the unchanged
thresholds. Exercise a qualified WENO request at 96 bits and a qualified MUSCL
request at 1024 bits. Each must refuse `invalid-parameters` at prefix zero.

## Statement and source bindings

Keep the original declaration names and report the exact types in the result
map and kernel audit. Bind each native qualification to the earlier commit
that supplies its final checked theorem and comparator statement. Apply the
original checklist against copied kernels and the independent final acceptance
to the complete workstream, including this amendment and the unchanged claims.
