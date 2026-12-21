# F9A transverse source transition

The F9 scientific proposal is frozen at `f271122ae9506fe69ee49ac2a81943f84a1570d7`.
The only live source affected by this transition is `CFDLean/Exec/FV/CartesianWeno.lean` from the exact
predecessor `63e28d2408a7b99d66547f4e7f07aa731c15415e`.

| Object | SHA-256 |
| --- | --- |
| Source predecessor | `d6fa843c9a81aeef2f1d34ce46ed9d16d038722172d6ba96954705c410b9cdbc` |
| Exact preview | `f48d6abec6030bb8ea5f79959f4a9d4c4cd193bc07a3c4d50ef06146bbfa8113` |
| Source successor | `dff641a929436f82d1246e3e0c689978ef49d8271b8bfb033b97062fdcf8c947` |

Extract the existing nonlinear blend verbatim as `blendTransverse`. The
periodic uniform block still builds the same four polynomial coefficients
from the same input differences and feeds them to that blend in the same
order. It must remain definitionally equal to the old body, including in
binary64. Show this using an independent old-path fixture, real/Float
specializations, and the historical comparator and replay. No scientific
quantity, pressure law, quadrature rule, CFL condition, selector or
existing theorem statement changes with this extraction.

Graded bounded tensor geometry in the frozen F9 scope needs a separate
cell-average moment fit for the same four polynomials. Its fit is a
geometry provider and will use this blend. Uniform periodic and physical
providers keep the established fit. The shared smoothness, ideal weights,
floating-point order and candidate blending have a single source. The
new geometry and numerical claims remain subject to the frozen F9
criteria and the cumulative independent review.

Keep the archived MD64 and prior source pins. Add a live transition check
that binds the independently reviewed scope and exact live successor
blob and digest before sending the exact predecessor bytes into the
historical pin checks. Bind the new live checks to the source commit's
ancestry and fail closed for unmatched bytes. Preserve the active import
list and `MD64_BLOCK_PINS` without changes.
