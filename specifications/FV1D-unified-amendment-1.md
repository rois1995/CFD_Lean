# Proposed FV1D-U amendment 1 for U-L3 width alignment

**Decision requested.** Independently freeze the width-alignment hypothesis for U-L3.
The review base is `afa398913c04022eb816566533ada8e40fc6c930`.

| Record | Revision |
| --- | --- |
| Original FV1D-U contract reviewed for freeze | `d7ff84b2575ea8b736b902f651081304f32853ce` |
| FV1D-U freeze merged into develop | `7daea958e8bc8d9b1678eb2ea9b8bc186ce73e73` |
| U1L-1 revision with the public unfolding equations | `bdf7c93da008ec1af9b94ef855cb2cd108cdfa93` |

[Original contract](FV1D-unified-proposal.md) · [Original freeze](../reviews/FV1D-U/Contract_Freeze.md) ·
[FV1D-U result map](FV1D-unified-results.json) · [U1L-1](https://github.com/rois1995/CFD_Lean/pull/120)

## Missing-width defaults

The accepted `widthAt` uses its `Zero α` instance when the width index is outside the array.
In `nuBackDiff` and `nuFwdDiff`, that instance is `Scalar.toZero`. In the accepted
`eulerComponent .minmod`, it is `Zero.ofOfNat0`, derived from `OfNat α 0` supplied by
`[∀ n, OfNat α n]`. The typeclasses impose no equality between those two values.
The instances used for Float, ℝ and ℚ agree on zero.

The [ReviewCases control](../benchmarks/ReviewCases/FV1DUnifiedAmendment1.lean) sets
`Scalar.toZero.zero = 1` on Int while keeping numeral zero equal to 0. For widths `#[1]`,
densities `#[1, 5, 9]`, owner index 1 and a validity predicate that accepts both raw traces,
the required MUSCL slope path returns left density 3. The accepted minmod reconstruction
returns 5 with the same arguments.

## Obligation to freeze

| ID | Added hypothesis | Binding targets |
| --- | --- | --- |
| U-L3 | Require `widths.size = u.size` for both equalities, with any in-range owner for the pair equality. | `CFDLean.Exec.FV1D.eulerMusclCell_minmod`, `CFDLean.Exec.FV1D.eulerMusclStep_minmod` |

Every original U-L3 argument and quantifier remains in place. The selected minmod pair equals
the accepted pair pointwise, and the minmod Forward Euler step equals the accepted reconstructed
step as an array, for every unused `ε`. The current cell, predecessor and successor are all
indices of the state array. Width alignment makes those indices valid in the width array, so all
three lookups read the same stored widths. The hypothesis adds no width-sign condition.
The theorem names, conclusions, binding targets and other claims retain their original scope.

## Audit of the other FV1D-U claims

| Claim | Finding |
| --- | --- |
| U-L1 | Mesh aligns every width with its stored cell, including the periodic neighbors of the owner. |
| U-L2 | Mesh aligns widths for both the reconstruction and the Forward Euler update. |
| U-L4 | Mesh gives aligned lookups. Admissibility follows from paired fallback with an admissible owner. |
| U-L5 | Mesh aligns the constant field with every width read by the reconstruction and update. |
| U-L6 | Mesh aligns the real weighted totals and the conservative update with the same cells. |
| U-S1 | Mesh aligns the initial widths. Each FE update keeps the field length, as do the blends of equal-length fields. |
| U-S2 | The real stage totals use the original widths throughout. FE updates and blends preserve the alignment. |
| U-S3 | Each constant FE output and each blend has the initial field length and stays on the aligned mesh. |
| U-S4 | The Mesh hypothesis applies to the FE input under consideration. The paired fallback uses the current owner. |
| U-B1 | Mesh aligns the graded first-order and WENO FE stencils at each stage. The stages preserve field length. |
| U-B2 | Mesh aligns the real weighted totals across all FE outputs and SSP blends. |
| U-B3 | Mesh aligns the constant field with the fixed widths throughout each composition. |
| U-I | Each selector equation compares dispatch with its literal target, using the same arithmetic instances on both sides. The Euler minmod FE branch calls the accepted reconstruction directly. |

Only U-L3 needs an amendment.

## Controls and driver impact

The control checks both mismatched left densities and compares both endpoints for all owners on
the aligned widths `#[1, 1, 1]`, with the same deliberately different zeros. Integration CI
builds the control through the existing opt-in `ReviewCases` library.

The driver already enforces one width per cell for explicit meshes and constructs an aligned,
replicated width array for the implicit uniform reconstruction routes. Driver behavior is unaffected.
