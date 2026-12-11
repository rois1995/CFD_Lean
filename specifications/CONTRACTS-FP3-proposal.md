# CONTRACTS FP3 · A priori binary64 bounds for Burgers SSPRK3

Freeze the blend, staged-step and trajectory statements for uniform periodic first-order Burgers with Rusanov and SSPRK3. The starting revision is `34ee30775baa0a41d73f01f24f5ed03010ded06d`. Reuse [FP2](CONTRACTS-FP2-proposal.md), [E1S](E1S-ssprk3-proposal.md) and their accepted results. [Result map](CONTRACTS-FP3-results.json)

## Principles compliance

Use the existing Burgers spatial evaluator, `axpby` blend and SSPRK3 schedule. Use FP1 primitive arithmetic lemmas and FP2's FE bound. Use the accepted E1S local budget, exact stage box and SSPRK3 contraction. The only new numerical evidence computes the two a priori blend bounds and a common box guard for the five outputs. This applies [principles 2, 8, 9, 10, 11, 14 and 18](../roadmap/PRINCIPLES.md). No change to traversal, scheduling, floating-point operation order or reported certificate is in this first proof batch.

## Claims and hypotheses

Let `N>0`, decoded width `d>0`, and decoded nonnegative timesteps at most `T`. Take a rational machine-stage envelope `A≥0`. Use the existing FP2 defect `D = (forwardEuler A d T).error` and its peak guard. Use the three FE outputs `Y₁,Y₂,Y₃`, middle blend `Z` and final blend `W` from the exact word order of [E1S observe](../CFDLean/Exec/E1/SSPRK3Checker.lean).

### FP3-BLEND

For decoded operands in `[-A,A]`, apply FP1 to the actual two products followed by the sum in `axpby`. Given exact decoded coefficients `a,b`, use the `Bound` majorant `((input |a|).product (input A)).sum ((input |b|).product (input A))`. The peak must fit the FP1 finite range. Prove finiteness of both products and the sum, and a per-cell error bound given by the majorant's `error` relative to the blend with the same decoded coefficients. The stage and trajectory statements take `kernelCoefficientWords = coefficientWords` explicitly. Lean checks the modeled equality for the four accepted E1S words. The native run binding must also verify the words of the compiled artifact. Set `R₂` and `R₃` to the bound's errors for `(3/4,1/4)` and the decoded `(thirdQ,twoThirdsQ)`. Keep half the least subnormal in each product's budget. Use the existing E1S correction for the difference between decoded and mathematical final coefficients.

### FP3-STEP

For a decoded input amplitude bound `M≥0`, require `4AT≤d`, the FE and blend peak guards, and `M+G≤A` with `G=3D+R₂+R₃`. Prove these bounds for the decoded outputs in order.

| Output | Amplitude bound |
| --- | --- |
| `Y₁` | `M+D` |
| `Y₂` | `M+2D` |
| `Z` | `M+2D+R₂` |
| `Y₃` | `M+3D+R₂` |
| `W` | `M+G` |

For each FE application use exact box preservation in the smaller box for its decoded input and the FP2 defect computed once at `A`. For each blend use nonnegative decoded coefficients with sum at most one. Prove every stage and blend output decodes to a finite rational. Instantiate the accepted E1S `local_bound` with `(D,D,R₂,D,R₃)`. Its `localBudget A` is the weighted L¹ local bound per `N*d` against the exact stage map. The final coefficient term `A / 2^54` is present exactly once.

### FP3-TRAJ

For initial amplitude `B₀≥0` and at most `K` decoded timesteps, require the same guards and `B₀+K*G≤A`. Induct on the schedule using the stage bound at `M=B₀+k*G` and accepted exact SSPRK3 box retention and L¹ contraction at each timestep. For every prefix `k` prove `d*l1Distance(machine, exact)≤k*N*d*localBudget A`, including zero. The exact reference starts from the decoded initial words and uses the same decoded timestep schedule and exact SSPRK3 coefficients.

## Executable crosswalk and pins

Bind the exact word computation first to [E1S observe and observe_output](../CFDLean/Exec/E1/SSPRK3Checker.lean). Use the accepted stage-word and whole-step equalities for any second shared executable path whose arithmetic order is proved equal. A later manifest tranche must bind the actual driver callbacks, coefficient words, saved observations and compiled provenance. Its qualification and rejection rules need their own amendment at the accepted proof revision. A pure theorem supplies no native run certificate without those bindings and evidence.

## Acceptance checks

1. Freeze independent FP satellite statements for the blend, staged step and trajectory. Compare whole reachable definitions, check the axiom set and verify the proven relation to each advertised entry point. Use the existing FP comparator and an independent arithmetic control.
2. Reuse the four-cell periodic Burgers comparison inputs with SSPRK3 and its accepted diadic and shadow checkers. Compute all stage and prefix bounds independently with rational arithmetic and compare to decoded native words and the exact schedule. Check both the stage envelope and the final weighted L¹ inequality. Include a final coefficient error control and a half-subnormal product control.
3. Exercise an overflow guard, an initial box with no space left for a positive growth bound, and the CFL control `TA/d=2/5`. The CFL control must fail the sufficient `4AT≤d` check even if the driver can run the case.
4. Review the three proof tranches as one coherent batch on their integrated revision. Keep the existing manifest claims at their accepted scope until the separate run binding qualifies.
