# C1b independent implementation acceptance

Claude Opus 5.5 at medium effort reviewed the implementation on the integrated `develop` revision `c281eb1d38e82ee355e9a0c046e90bd094854f21`. The [result map](../../specifications/CONTRACTS-C1b-results.json) binds 16 declarations to the [frozen scope](../../specifications/CONTRACTS-C1b-proposal.md). The reviewer inspected the supplied evidence. The kernel and CI results came from the recorded builds.

## Integrated pull requests

- [#234](https://github.com/rois1995/CFD_Lean/pull/234) merged as `8da5cab2cef577d30eba2b996101d7a7af06450c`. [CI run 48411043114](https://github.com/rois1995/CFD_Lean/actions/runs/48411043114) checked tree `b68fd8b5db5f7381b00bc0c7ff329ab6ad0e25d4`.

- [#235](https://github.com/rois1995/CFD_Lean/pull/235) merged as `3df25bad8d2fc4821bd112f23878386034606f1a`. [CI run 48413084555](https://github.com/rois1995/CFD_Lean/actions/runs/48413084555) checked tree `4bc3d4282e94ab45eb50109cdb197acc331c9f6d`.

- [#236](https://github.com/rois1995/CFD_Lean/pull/236) merged as `c281eb1d38e82ee355e9a0c046e90bd094854f21`. [CI run 48416954659](https://github.com/rois1995/CFD_Lean/actions/runs/48416954659) checked tree `1900295014a08d1523f0956f23a3917dcf71af01`.

The C1 review ran in parallel. Its separate final approval for develop revision 509e0da2516987ef08e9e04ce23118b4e3648512 is [recorded on #232](https://github.com/rois1995/CFD_Lean/pull/232#issuecomment-7576965614).

## Final reviewer disposition

Final dossier SHA-256 `5b143c1cef0b1eb3fbbd1c5c7fcf22f3b14d8c4b25bb02d37ff26e7d52150ac6`.

> APPROVE c281eb1d38e82ee355e9a0c046e90bd094854f21
>
> I reviewed only the supplied material. I did not run Lean or CI. I recomputed all fixture controls by hand. All 16 bound declarations in the result map exist and match the frozen claims.
>
> ## Dispositions
>
> **C1b-TRACE: ACCEPTED**
> - `euler_minmod_selected` connects the actual guarded `lift` trace to `EulerTraces.select` (the archived FVT pair). It uses `eulerModel γ`, which uses Real.sqrt.
> - `euler_minmod_trace_domain` gives strict admissibility of both traces and `(l k + r k)/2 = u c k` for each component.
> - `euler_minmod_profile_pair` and `euler_minmod_profile_domain` give the same results on `FV1D.eulerCell .minmod` with `Array.replicate u.size dx` and `0 < dx`.
> - The statements do not need `1 < γ`. That makes them stronger than the frozen text, so this is acceptable.
> - My control checks:
>   - Negative-pressure case: the minmod slope is (1/2, 1, 1/2). The raw right trace is (5/4, 3/2, 19/25). Its pressure is 19/25 − 9/10 = −7/50. The guard rejects it, so both traces become the mean.
>   - Seam case: every `contact r` has pressure 1. Cell 0 gets slope (1, 2, 2) across the seam. The traces are `contact 3/2` and `contact 5/2`. They are admissible, so the slope stays.
>   - Singleton: the slope is 0, so the traces equal the mean.
>
> **C1b-UPDATE: ACCEPTED**
> - `advance_reconstructed_cell` is the assembled step through canonical periodic scatter at unit area.
> - `advance_reconstructed_halves` follows by plain algebra: ½(left + right) = mean − (dt/w)(H(r,q) − H(p,l)), with s = 2dt/w. This is correct.
> - The equality does not assume admissibility.
> - The internal transfer `flux 1 l r` appears only in `localUpdate`, which is proof data.
> - `advance_reconstructed_mem` needs only that K is convex.
> - The flux is generic, which matches "any transfer used consistently."
> - There is one added premise, `RealStateOps model`. It says the model operations are the module operations. The Euler instance supplies it through `eulerOps`.
>
> **C1b-E: ACCEPTED**
> - `eulerMinmodCFL` uses a₋ = speed(p,l), a₀ = speed(l,r) and a₊ = speed(r,q). It computes them on the selected old traces with `speed 1`. The CFL bounds are dt(a₋+a₀) ≤ dx and dt(a₀+a₊) ≤ dx.
> - `euler_minmod_admissible` builds a periodic line of 2n half-cells. The seam index lemmas hold for n = 1 and n = 2. The proof applies C1 `euler_admissible` at width dx/2. Its threshold is dt(a+b) ≤ 2·(dx/2) = dx, which matches the freeze. The proof then joins the two halves through `advance_reconstructed_mem`.
> - `euler_minmod_step_profile` is an exact array equality with `FV1D.eulerForwardEuler (.muscl .minmod) (.uniform dx)`. `euler_unitFace` checks the face flux.
> - My control checks:
>   - T2 traces: (0,0), (0,1), (1,1), (1,0).
>   - T2 face fluxes: 0, 1, 1, 0.
>   - T2 output with dt = 3/4: (0, −1/4, 1, 5/4). This is correct.
>   - External-face test: (3/4)(1/2) = 3/8, which is below 1/2.
>   - Internal rate: rate(0,1) = 3/2. Then (3/4)(7/4) = 21/16, which exceeds both 1/2 and 1.
>   - The T2 model uses [0,1] in both its predicate and its Boolean guard, as the freeze requires.
>   - Euler rest states: speed is 1. The CFL bound is exactly tight at dt = 1/2. The face flux is ((a−b)/2, (a+b)/4, (a−b)/4). Cell 1 updates to (2, −3/8, 1), with pressure 1 − 9/256 > 0.
>
> **C1b-TVD: ACCEPTED**
> - `uniform_muscl_profile` and `graded_muscl_profile` are exact equalities with the accepted ZMod steps. The graded one goes through `nuLimiterEulerStepArray_eqGeneric` and `_refines`, as the spec requires.
> - `uniform_muscl_stable` has the premises SlopeBounded θ, θ ≤ 2 and (4+2θ)·dt·max ≤ dx.
> - `graded_muscl_stable` has the premises MeshRatio θ and 8·dt·max ≤ width j.
> - `uniform_minmod_stable` and `graded_minmod_stable` use θ = 1. The graded proof derives MeshRatio 1 from positive widths.
> - Restricting `L` to the `Limiter` enumeration meets the freeze condition that each slope must bind to the accepted slope.
> - My control checks:
>   - Uniform output: (49/512, 119/256, 481/512). TV = 27/16, which is at most 2.
>   - Graded output: (109/1152, 551/1152, 1093/1152). TV = 41/24. Mass is 2, so mass is conserved.
>   - Both fixtures meet their CFL bounds, with the graded one exactly at the bound.
>   - θ = 2 on widths 1 and 2 needs 4 ≤ 3, so it fails as expected.
>
> ## Preservation and CI
>
> - The tree of `c281eb1` (`1900295…`) equals the tree in the green run 48416954659, so the owner-approved reuse applies.
> - All raw-type pins hold (981 unchanged). The audit allows only the axioms `propext`, `Classical.choice` and `Quot.sound`, with no unsafe code.
> - The work is additive, and I see no C1 three-state refactor.
>
> ## Limitations
>
> - I did not get the source for these definitions: `lift`, `advancePeriodic`, `eulerModel`, `rusanov`, `Conservative.Admissible`, `uniformBurgersMUSCL`/`gradedBurgersMUSCL`, `MeshRatio` and `eulerForwardEuler`. I relied on the pins, the dependency lists and my control recomputations.
> - The production profile takes the admissibility guard as a parameter. These results cover the guard `(eulerModel γ).testAdmissible`.
> - The Euler output control checks only cell 1. The trace controls use `id` instead of sqrt; this is acceptable because the guard reads only density and pressure.
> - C1b-E reuses C1 `euler_admissible`. C1's own scientific acceptance is still pending and has a separate scope.
> - The steps `native`, `Paranoid comparator` and bridge judging were skipped. Native arithmetic, PDE convergence and other schemes are out of scope.
> - The field `status` in `CONTRACTS-C1b-results.json` still says "implementation pending". You can update it after you record this acceptance.
>
> ## Blockers
>
> None.
>
> **What you do now:** Record this APPROVE for `c281eb1d38e82ee355e9a0c046e90bd094854f21`. Then update the result-map status.
