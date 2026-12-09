# FV1D case-file-only driver acceptance

The independent reviewer accepted [driver amendment 3](../../specifications/FV1D-driver-amendment-3.md) and its
migration in [PR #135](https://github.com/rois1995/CFD_Lean/pull/135) at the following revision.

> ACCEPT DRIVER AMENDMENT 3 for PR #135 at:
>
> 2b8fbe3c

The full reviewed SHA is `2b8fbe3c769fd8e18ef1713e4afc3b35ac6e3e71`, based on
`develop` at `4f45bbad0af866ce6d20ab509aa3ad08188985c8`. The reviewer found that every driver obligation
has a case-file mapping and that the measured binary64 differences satisfy the documented bounds.
The E1 and E1S examples reproduce the amendment-2 words. The review confirmed preservation of the accepted
proofs, dispatch, theorem bindings, raw types and historical records. It found no blocking items.
[Integration CI on the reviewed revision](https://github.com/rois1995/CFD_Lean/actions/runs/47300227093) ·
[Documentation CI on the reviewed revision](https://github.com/rois1995/CFD_Lean/actions/runs/47300226954)

The case transcript compares with the amendment-2 transcript at an absolute tolerance of `2e-12`.
The historical transcript retains the standalone driver's stdout, and the unified transcript retains the
amendment-2 flag invocations and numerical rows. The reviewed revision records the checksum manifest from
[Integration CI run 47298444766](https://github.com/rois1995/CFD_Lean/actions/runs/47298444766).
[Historical transcript](../../benchmarks/fv1d/burgers-uniform.txt) ·
[Unified transcript](../../benchmarks/fv1d/burgers-uniform-unified.txt) ·
[Case transcript](../../benchmarks/fv1d/burgers-uniform-case.txt)
