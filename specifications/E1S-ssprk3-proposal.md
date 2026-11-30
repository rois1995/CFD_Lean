# E1S proposal — binary64 SSPRK3 propagation for first-order Burgers

**Status: proposed for independent freeze review.** E1S uses the accepted [E1 one-step
certificate](E1-results.json), [E1P Forward Euler propagation](E1P-results.json) and
[Burgers B0–E0c statements](../reviews/Burgers-Implementation/Human_Signoff_2026-11-30.md).
The claim is an arithmetic enclosure relative to the exact-real discrete SSPRK3 trajectory.

## Inputs and reference trajectory

Use a nonempty periodic uniform grid with `N` cells, finite represented binary64 width
`dx > 0`, and one finite represented binary64 radius `A ≥ 0` for the box `B = [-A,A]^N`.
For each recorded timestep `dt_k`, require finite decoding, `dt_k ≥ 0`, and
`4 A dt_k ≤ dx` on the exact decoded values. Let `H_k` be the real Rusanov Forward Euler
map on this grid with those parameters. The reference is `V_0 = decode(U_0)` and
`V_{k+1} = S_k(V_k)`, where `S_k = Time.SSP.ssprk3 H_k` uses exact coefficients.
The [E0 array refinement](../CFDLean/Exec/Refinement.lean) identifies the reference with the
real instance of the [array kernel](../CFDLean/Exec/Kernel.lean). Each recorded timestep
fixes all three stages for that step. A shortened final step can use its own word.
The current first-order Burgers driver uses a fixed timestep and has no truncation path.

## Local machine-step contract

For one step, write `X = U_k` and denote the decoded observed stage outputs by `Y_1`,
`Y_2`, `Z`, `Y_3`, and `W = U_{k+1}`. Their machine operations in order are
`H_float(X)`, `H_float(Y_1)`, `axpby(3/4,X,1/4,Y_2)`, `H_float(Z)`,
and `axpby(fl(1/3),X,fl(2/3),Y_3)`. Check every observed state including the input
for finiteness, size and membership in `B`.

| Operation | Supplied nonnegative rational per-cell budget |
| --- | --- |
| Each Forward Euler evaluation | `e_1`, `e_2`, `e_3`, checked by E1 at the actual represented input of that evaluation. |
| First and last affine combinations | `r_2`, `r_3`, checked against the exact rational sum of products at the decoded machine operands and decoded coefficients. This comparison covers both product roundings and the addition. |

The expected coefficient words, in order, are `3fe8000000000000` (3/4),
`3fd0000000000000` (1/4), `3fd5555555555555` (1/3), and `3fe5555555555555`
(2/3). Require the actual coefficient words of the kernel to match. The first two
decode exactly. The last two differ from the exact coefficients by
`-1/(3·2^54)` and `-1/(3·2^53)`, respectively. Their contribution to the last
combination is bounded per cell by `c = A·2^-54`, using the box bound on
the decoded operands. Keep `c` explicit and separate from the operation rounding budget.

Use E1P-2 contraction for each Euler comparison. For a step starting from the same
represented input, the weighted L¹ error after `Y_2` is at most
`N·dx·(e_1 + e_2)`. After `Z` it is at most
`N·dx·((e_1 + e_2)/4 + r_2)`. The third Euler stage adds at most `N·dx·e_3`.
The last affine combination multiplies the resulting discrepancy by the exact
`2/3` and adds `N·dx·(r_3 + c)`. Thus the local weighted error is bounded by
`N·dx·b_k`, where

```text
b_k = (2/3) · ((e_1 + e_2)/4 + r_2 + e_3) + r_3 + A·2^-54
```

Here `b_k` is a weighted-distance budget divided by `N·dx`. The stage derivation
uses L¹ contraction throughout.

## Proposed obligations

| ID | Claim |
| --- | --- |
| E1S-1 | In the execution layer, check the three Euler budgets using E1 and the two affine budgets by exact rational comparison. Bind the supplied stage words and coefficient words to the logical `ssprk3StepArray` operations and prove the local weighted error bound above, including the decoded-constant contribution. |
| E1S-2 | For each admissible `dt_k`, prove that the exact SSPRK3 step preserves order and the cell sum on `B` and maps it into itself. Use E1P-2 for order, the B1 Euler sum and B2 SSP linearity for the sum, and B2 convex retention for the exact intermediate states and step output. Apply E1P-1 to obtain L¹ contraction. |
| E1S-3 | Prove the weighted prefix bound for the finite, potentially variable timestep sequence. Use the local certificate starting at `U_k`, then contract its initial discrepancy from `V_k` using E1S-2. Prove exact stage retention on each prefix and check machine stage retention on the trace. State the per-cell corollary separately. |
| E1S-4 | Implement a fail-closed trace checker and prove acceptance sound for E1S-1 through E1S-3. Attach the accepted or rejected result to a saved, opted-in `fv1d` run, using the actual stages consumed by that run. Exercise the native controls below. |

With `D_k = dx·Σ_i abs(U_{k,i} - V_{k,i})`, the initial discrepancy is zero.
The triangle inequality gives `D_{k+1} ≤ D_k + N·dx·b_k`. Hence
`D_k ≤ N·dx·Σ_{j<k} b_j` at every prefix, and each cell has
`abs(U_{k,i} - V_{k,i}) ≤ D_k/dx ≤ N·Σ_{j<k} b_j`.
The per-cell corollary can be loose on large meshes.

## Checker and structured run evidence

Take the initial word array and a nonempty ordered sequence of step records.
Each record contains the timestep word, the five stage-output arrays and the five supplied
budgets. The first input comes from the initial array. Each later input comes from the
previous output. Check any separately supplied input or final-state identity against those
words. Reject incomplete traces, shape mismatches, invalid parameters, wrong coefficient
or stage words, nonfinite values, box or CFL breaches, and insufficient budgets.
Recompute the logical kernel operations for the word comparisons. The solver must
use the same observed stage arrays it records, including the terminal output.
A structured-run claim requires coverage of every executed timestep.

Extend the [PR #94 run evidence](../FVMain.lean) with an optional E1S object alongside
existing one-stage evidence. Keep existing format-version-1 fields and their semantics.
Record the status and checker result, E1S contract pin, arithmetic backend, executable
SHA-256, claimed build revision, Lean toolchain, expected and observed coefficient words,
width and box words, step count, initial state identity and full ordered trace (inline or
in a referenced hash-pinned artifact). Record exact rational weighted prefix bounds and
the per-cell corollary for accepted runs. The object names the scope and exclusions.
Ordinary runs retain their behavior. Unsupported requests have an explicit out-of-scope
status. Failed in-scope requests have a rejected status and provide no certified bound.

Applying the logical result to a native run assumes faithful execution of the compiled
kernel and checker, faithful word recovery, and accurate caller-supplied build provenance.
The trajectory starts from the represented initial array supplied to the solver.
Initialization, timestep selection, driver logic and diagnostics, and discretization
error are excluded. Limiter/MUSCL/WENO paths, explicit/nonuniform widths, Euler, and other
dimensions are outside scope.

## Controls and freeze gate

Run the [independent Python oracle](../benchmarks/ReviewCases/e1s_ssprk3_oracle.py).
Its fixture checks all five stage arrays of each step, coefficient words, local budgets,
decoded box/CFL conditions, and exact-rational comparisons at each prefix for two distinct
timestep words. The implementation will replay the pinned words in a compiled control.
The oracle is feasibility evidence for the fixture.

In hosted CI, save a complete run on the default first-order Burgers path with a safe
explicit CFL (for example `0.2`) and compare its final words with those of the same
uncertified run. Check the accepted certificate, complete trace and exact prefix bounds.
The driver default `0.4` normally gives `A·dt/dx ≈ 0.4` even with the smallest initial
box, outside the sufficient E1P condition `A·dt/dx ≤ 1/4`. Preserve the ordinary default
and record rejection when its represented parameters fail the check. Exercise separate
rejections for CFL, an out-of-box stage, nonfinite data, a wrong constant word, a wrong
stage word, an incorrect step count, a cell-size mismatch, and zero budget on an operation
with measured rounding. Include a feasible trace with a shortened second timestep.

Independent review should settle the local budget, the variable-timestep trace interface,
the conservative CFL and the driver behavior before implementation. Bind declarations and
run controls after the exact proposal revision is frozen.
