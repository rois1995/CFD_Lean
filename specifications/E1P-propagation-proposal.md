# E1P proposal — L¹ propagation for binary64 Burgers Forward Euler

**Status: proposed for independent freeze review.** The accepted [E1 one-step certificate](E1-results.json)
bounds local arithmetic error. The [E1T experiment](../references/E1-trajectory-experiment.md) checks a small
trajectory by exact rational replay. E1P would propagate the local E1 budgets using contraction of the
exact-real step on a shared box.

## Domain and CFL

Use a periodic uniform grid with `N > 0` cells and fixed finite represented binary64 `dx > 0` and `dt ≥ 0`.
Use a finite represented binary64 box radius `A ≥ 0` and the box `B = [-A,A]^N` in `Fin N → ℝ`. Write
`H = Rusanov.eulerStep (finGrid N) dx dt` with the represented parameters interpreted as reals.

For left, centre and right values `l,c,r`, the update is
`G(l,c,r) = c - (dt/dx) · (F(c,r) - F(l,c))`. B1 flux monotonicity gives monotonicity in
`l` and `r`. For `c ≤ c'` with all four values in `[-A,A]`, B3-K supplies a bound of
`2A · (c'-c)` for each of the two changes in face flux. It follows that
`G(l,c',r) - G(l,c,r) ≥ (1 - 4A·dt/dx) · (c'-c)`.
Thus the sufficient CFL check is **`4A·dt ≤ dx`** on the exact decoded parameters.
Compare the three arguments in sequence to obtain order preservation of `H` on `B`,
including when periodic indices coincide. This condition also gives `2A·dt ≤ dx`,
so `eulerStep_mem` proves exact box retention by induction.
[B1 flux monotonicity](../CFDLean/Schemes/Burgers/RusanovStability.lean) ·
[B3-K flux bounds](../references/Burgers-B3.md#b3-k--lipschitz-certificate) ·
[Exact box retention and sum conservation](../CFDLean/Schemes/Burgers/RusanovSSP.lean)

## Proposed obligations

| ID | Claim |
| --- | --- |
| E1P-1 | In the numerical core or time layer, prove that a map on `Fin N → ℝ` which preserves order and the cell sum on a coordinatewise box contracts `Σᵢ abs (uᵢ-vᵢ)` there. For `m = min(u,v)` and `M = max(u,v)` pointwise, both states belong to the box. Every output difference in absolute value is at most `H(M)ᵢ-H(m)ᵢ`. Summing and using preservation of both sums gives the claimed inequality. |
| E1P-2 | Prove order preservation for the periodic Burgers Forward Euler map under the derived CFL condition. Apply E1P-1 using `eulerStep_sum`, and transfer through `eulerStepArray_refines`. |
| E1P-3 | Compare the decoded machine trajectory `U_k` with `V_k = H^k U_0`. Check membership of every `U_k` in the shared box and prove membership of every `V_k` using E1P-2's CFL condition and `eulerStep_mem`. For every step `k`, E1 acceptance at budget `b_k` supplies `abs (U_{k+1,i} - H(U_k)_i) ≤ b_k` for each cell. Prove the weighted L¹ bound below at every prefix and state the per-cell corollary separately. |
| E1P-4 | Implement a fail-closed checker of a supplied trace and prove its successful result sound via E1P-3. Exercise the positive, negative and long-run controls below. |

Write `D_k = dx · Σᵢ abs (U_{k,i} - V_{k,i})`. Then `D_0 = 0` and the triangle inequality,
local E1 bounds and contraction give `D_{k+1} ≤ D_k + N·dx·b_k`. At prefix `k` the production claim is
`D_k ≤ N·dx·Σ_{j<k} b_j`. The per-cell corollary is
`abs (U_{k,i} - V_{k,i}) ≤ D_k/dx ≤ N·Σ_{j<k} b_j`.
Order preservation is used for L¹ contraction only. There is no L∞ contraction claim
or secondary exponential bound in this proposal.

## Proposed checker

Take represented binary64 `dx`, `dt` and `A`, one nonnegative rational budget per step,
and a trace of binary64 arrays containing the initial state and one state per step. Check that the
state count equals one plus the budget count, and that every state has the same positive cell count.
Decode the parameters and every state with the accepted E1 decoder, enforce the box and CFL, and
match each successor word-for-word to the existing `Float` `eulerStepArray` from its predecessor.
Reuse `checkStep` for the local comparison. An accepted zero budget requires an exact local update.
On success return the exact rational prefix bounds, beginning at zero. A failed check returns no
certificate. Rational step execution is local to each E1 comparison. The checker carries no
rational exact-trajectory state.

The logical result relates Lean's Float step to the exact-real discrete trajectory. A claim about
recorded native execution assumes faithful execution of the compiled kernel and checker and faithful
recovery of the binary64 words. E1P covers the represented inputs and the fixed timestep actually used.
Initialization, decimal parsing, timestep selection, SSPRK, reconstruction, WENO, Euler,
nonuniform meshes and PDE or discretization error are outside scope.
[One-step checker and soundness](../CFDLean/Exec/E1/Budget.lean) ·
[Real refinement](../CFDLean/Exec/Refinement.lean)

## Controls and freeze decision

- Replay the original E1T three-cell fixture at `dx=3`, `dt=1` and `A=2`. Reproduce its words and
  exact discrepancies and compare them with the budget sums as a numerical cross-check. Require
  production CFL rejection. This timestep also fails order
  preservation on the box: with both neighbours `-1`, increasing the centre from `3/2` to `2`
  decreases the updated centre from `1/4` to `0`.
- Use `dx=3`, `dt=1/4`, `A=2`, `[1,2,0]` and three budgets of `2^-52` for a paired accepting
  case. Compare every prefix bound with a separate exact trajectory replay.
- Use 64 cells and 256 steps with `A=1`, `dx=1/64`, `dt=1/256`, initial cell
  `((i mod 16)-8)/16`, and a fixed budget of `2^-48` per cell and step. Record checker time
  as an empirical observation for the identified executable and platform. Check only local exact
  steps on this case.
- Check rejection for CFL, box, nonfinite words, size or trace mismatch and a zero budget on a
  rounded step. Use `dt=3/8` with the same state and width for an exactly represented first update
  accepted at zero budget on the CFL boundary.

Run the [proposal oracle](../benchmarks/ReviewCases/e1p_propagation_oracle.py) with Python 3.
It supplies independent exact arithmetic and an operation-ordered binary64 replay for the two
short cases, and checks local budgets on the long case. It is experimental evidence for review.

The reviewer should decide whether to freeze the conservative CFL, the prefix-bound statement,
the trace interface and the E1T fixture reused as a control. The [draft result map](E1P-results.json)
assigns result IDs. The independent freeze precedes Lean implementation.
