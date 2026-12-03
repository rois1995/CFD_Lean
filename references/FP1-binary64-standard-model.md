# FP-1 binary64 standard model

The [independent freeze](../reviews/FP1/Contract_Freeze.md) covers FP-1a–FP-1d of the
[FP-1 proposal](../specifications/FP1-binary64-standard-model-proposal.md). The implementation is the separate Lake
package [`fp/`](../fp/CFDLeanFP.lean), library `CFDLeanFP`, namespace `CFDLeanFP.Binary64`. It composes
[FloatLib](https://github.com/lean-dojo/FloatLib) at `7835e85cafd3cc9af7ebfe194fa36c51f5e7a97c` (MIT). FloatLib
file:line references below are relative to `FloatLib/Floats/Formats/` at `7835e85c`.
The [result map](../specifications/FP1-results.json) binds the declarations. The [independent implementation
acceptance](../reviews/FP1/Acceptance.md) is recorded.

## Downstream interface

FP-1b, FP-1c, FP-1d and the constants `u`, `eta`, `maxFinite` are stated over core `Float`,
`CFDLean.Exec.E1.value` and `ℚ`. Each real corollary (suffix `_real`) casts the rational form to `ℝ` and is bound
under the same result ID (binding rule 1). FloatLib definitions occur only in FP-1a (binding rule 2).

The three constants are trusted definitions. The challenge imports them from the solution module
`Binary64/Constants.lean`, so the comparator does not check them. They are reviewed by hand against the proposal, and
`evidence/SHA256SUMS` hashes the module.

| ID | Declarations | Proof route |
| --- | --- | --- |
| FP-1a | `value_toReal_ofFloat` | `value_eq_match` restates the body of `E1.value` by unfolding, with no change to E1. `Binary.toModel_ofFloat` (`IEEE754/Native/Representation.lean:74`, `7835e85c`) and `Model.toModel_ofFloatModel` (`IEEE754/Native/Model.lean:118`, `7835e85c`) reduce the import to `x.toModel.unpack`; `Model.toReal_eq_unpackedToReal_toModel` (`BinaryInterchange/Model/RealSemantics.lean:224`, `7835e85c`) and a case split on the unpacked value close it. |
| FP-1b | `add_error`, `sub_error`, `mul_error`, `div_error` and their `_real` corollaries | Import the core operation as the FloatLib model operation: `Binary.ofFloat_add_of_isFinite` (`IEEE754/Native/AddSub.lean:242`, `7835e85c`), `ofFloat_mul_of_isFinite`, `ofFloat_div_of_isFinite` (`IEEE754/Native/MulDiv.lean:574`, `:583`, `7835e85c`). Then `Model.abs_toReal_add_sub_le_unitRoundoffAt` (`BinaryInterchange/Analysis/StandardModel.lean:456`, `7835e85c`) for `+`, and `Model.toReal_mul_eq_roundAt` / `toReal_div_eq_roundAt` followed by `Model.abs_roundAt_sub_le_unitRoundoffAt` (`BinaryInterchange/Analysis/StandardModel.lean:338`, `7835e85c`) for `×` and `÷`. FP-1a converts each operand and the result. `−` is FP-1b(`+`) for `x` and `-y`, through `float_sub_eq_add_neg` and FP-1d negation. |
| FP-1c | `add_isFinite`, `sub_isFinite`, `mul_isFinite`, `div_isFinite` and their `_real` corollaries | The same import step, then `Model.isFinite_add_of_abs_toReal_add_le_posMaxFinite` (`BinaryInterchange/Arithmetic/Semantics.lean:100`, `7835e85c`), `isFinite_mul_of_abs_mul_le_posMaxFinite` (`:216`, `7835e85c`) and `isFinite_div_of_abs_div_le_posMaxFinite` (`BinaryInterchange/Arithmetic/DivisionSemantics.lean:119`, `7835e85c`); `b ≠ 0` gives `isZero = false` through `Model.toReal_eq_zero_of_isZero`. `maxFinite` is `Model.toReal_posMaxFinite_ieee` (`BinaryInterchange/Arithmetic/Finiteness.lean:31`, `7835e85c`). `−` as in FP-1b. |
| FP-1d | `value_neg`, `value_abs`, `le_iff`, `value_max`, `value_two` and their `_real` corollaries | Proved on Lean's unpacked binary64 values. Negation and `Float.abs` act on the sign only (`unpack_neg`, `unpack_abs`, from the packing lemmas of the `−` route). The order: `canon_of_unpack` shows that an unpacked finite value has `m < 2^53`, `e ≥ −1074`, and `e = −1074` when `m < 2^52`; on such values core `UnpackedFloat.compare` (exponent, then mantissa) is the comparison of `m·2^e` (`then_eq_compare`); the sign and zero cases follow, so `−0 ≤ +0` and `+0 ≤ −0`. `max` follows from the order by cases. The literal is one `decide +kernel`. |

`float_sub_eq_add_neg` (module `SubAsAddNeg`) is the spike route of the proposal: `UnpackedFloat.sub` is
`UnpackedFloat.add` of the negated second operand, and packing commutes with negation through
`Model.unpack_pack_unpack` (`IEEE754/Native/Model/Representation.lean:125`, `7835e85c`), `unpack_pack_notANumber`
(`:111`, `7835e85c`) and `Model.unpackSign_packComponents` (`BinaryInterchange/Model/Lean.lean:228`, `7835e85c`).
FP-1 does not compose FloatLib's subtraction lemmas.

## Modules

| Module | Content |
| --- | --- |
| `Binary64/Constants.lean` | `u = 1/2^53`, `eta = 1/2^1075`, `maxFinite = (2^53 − 1)·2^971` and their FloatLib identities (internal) |
| `Binary64/Decode.lean` | `value_eq_match`, FP-1a |
| `Binary64/SubAsAddNeg.lean` | `float_sub_eq_add_neg` |
| `Binary64/Bridge.lean` | internal: operand finiteness and the import of `+ × ÷` as model operations |
| `Binary64/Exact.lean` | FP-1d |
| `Binary64/StandardModel.lean` | FP-1b |
| `Binary64/Overflow.lean` | FP-1c |
| `Binary64/Controls.lean` | C1–C8 and the C3–C5 theorem instances |
| `Challenges/FP1.lean` | the comparator challenge: every bound statement and control with `sorry` |
| `Audit.lean`, `check_audit.py` | `#print axioms` of every FP-1 declaration and every composed FloatLib and core lemma; the check of axioms and bindings |

## Controls

C1–C8 are the frozen closed `decide +kernel` checks. C3 and C4 are also instances of FP-1b: the bound holds, the
error equals `eta`, and `u·|a·b|` alone is smaller than the error. C5 is an instance of FP-1c: `|a + b| ≤ maxFinite`
fails and the sum is infinite.

## Verification

The FP verification workflow (`.github/workflows/fp-verification.yml`) runs `fp-build` (stage, toolchain and
manifest checks, FloatLib from source, `CFDLeanFP`, the challenge, the axiom audit and the binding check) and
`fp-comparator` (one paranoid comparator run per configuration in `fp/comparator/`, with Lean's default kernel and
the five external kernels). The root `scripts/verify.py` checks that each binding is declared in `fp/` and stated
in the challenge, and hashes the `fp/` sources and pins into `evidence/SHA256SUMS`. FP-1 declarations are not in
the root inventory or the root catalog, because the root build does not import FloatLib.
