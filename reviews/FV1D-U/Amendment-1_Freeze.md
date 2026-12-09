# Independent freeze of FV1D-U amendment 1

The independent reviewer approved the U-L3 amendment in [PR #122](https://github.com/rois1995/CFD_Lean/pull/122)
with no blocking items. The verdict supplied by the owner reads:

> Accept for independent freeze. N1–N4 are clarifications and recording; none changes the claim.

| Pin | Value |
| --- | --- |
| Reviewed revision | `1b37aef4f5c910229b61c3df75801369e9686869` |
| Reviewed base | `afa398913c04022eb816566533ada8e40fc6c930` |
| Amendment SHA-256 | `d0079ffe9e11f983f4a3c426010ef2ccdccc5ab7178e076701a525b6c3ba8747` |
| ReviewCases control SHA-256 | `9ecdb255e7fb69ccfc5929703963b1d825873e605bfaf4158d496f975c0efd93` |

| Claim | Binding targets | Added hypothesis |
| --- | --- | --- |
| U-L3 | `CFDLean.Exec.FV1D.eulerMusclCell_minmod`, `CFDLean.Exec.FV1D.eulerMusclStep_minmod` | `widths.size = u.size` for both equalities. |

The pair equality retains any in-range owner. The step equality includes the empty array.
The [original freeze](Contract_Freeze.md) still governs every other hypothesis, conclusion and binding.

## Missing-width defaults

`reconstructedStep` takes its width-lookup zero from its `[Zero α]` argument. The new Euler
MUSCL call supplies `Scalar.toZero`. The accepted reconstructed Euler call in the U-L3
comparison can resolve this argument via `Zero.ofOfNat0` from `[∀ n, OfNat α n]`, just as
the accepted minmod component reconstruction does. Alignment keeps every width read in
range for the step and for both trace paths.

An alternative hypothesis equates the scalar zero `(Scalar.toZero : Zero α).zero` with
numeral `0` and also covers short width arrays. Alignment fits the driver’s one-width-per-cell
interface and leaves the arithmetic instances unconstrained.

## Implementation checkpoint

The verifier requires this freeze and pins the reviewed amendment and independent control
before U-L3 can be bound. The U-L3 implementation must replay the short-width mismatch and
the aligned full-pair equality with `#guard` against the real executable binding target
`eulerMusclCell .minmod`. The reviewed control, which builds its counterpart from the FVNA-M
slope functions, remains available independently of U1L-1.

[Reviewed amendment](../../specifications/FV1D-unified-amendment-1.md) ·
[Independent ReviewCases control](../../benchmarks/ReviewCases/FV1DUnifiedAmendment1.lean)
