# Writing fast and safe Lean proofs in CFD_Lean

Read this before you add a proof that computes (`decide`, `decide +kernel`, large `simp`/`norm_num` case splits).
It collects what we measured on the paper-1 (JST1) proofs, in Lean's kernel and in the five external kernels of the
paranoid comparator (rule 9). All rules keep the trusted base unchanged: the statement
and the Lean kernel. A faster proof is exactly as safe as a slower one, because a wrong shortcut does not compile.

## 1. Brute force first, then optimize

Land a working brute-force proof first (a closed computation checked by the kernel). A smarter proof can replace it
later. Keep `native_decide` forbidden: it trusts compiled code; use `decide +kernel`.

## 2. Keep case splits on an inductive type out of kernel loops

This is the largest effect we found. `Kind.cell`, `refZ` and `Kind.tets` are defined by a case split on
`Kind` (`.hex`, `.prism`, `.pyr`). Inside a `decide +kernel` loop the kernel evaluates such a case split again on
every iteration; it does not share the result. Measured (hexahedron, 384 sub-tetrahedra):

| Computation | Time |
|---|---|
| `Kind.hex.tets.length = 384` (list built through `Kind.cell`) | 435 s, 6.7 GB |
| the same list built from `RefCell.hex` directly | about 2 s |
| P3 check `localOK .hex` through `Kind` (whole module `Item11cBase`, CI) | 1496 s |
| the same check with plain arguments (whole module, local) | 53 s |

Pattern: write the check once with the data as plain arguments, rewrite the original check into it by `rfl`
(cheap: the kernel unfolds the case split once), then compute.

```lean
def checkKg {n : ℕ} (C : Cell3 n) (R : Fin n → Z3) (S : Z3) (z : Fin n) : Bool := ...   -- no `Kind` inside

theorem checkK_hex : checkK .hex = true := by
  rw [show checkK .hex = checkKg RefCell.hex hexR (4, 4, 4) 0 from rfl]
  decide +kernel
```

See `CFDLean/Papers/JST1/Proofs/Item11cBase.lean` (`checkKg`, `localOKg`).

## 3. Do not re-evaluate a large set inside a quantifier

A statement such as `∀ S ∈ bdTrisOf M, P S` makes the kernel build the whole `Finset` (a `biUnion` and `filter`
over all cells) and may recurse very deeply. Test each candidate directly instead and derive the set form with a
short ordinary proof. Facts that follow from a definition (for example "a boundary triangle belongs to one cell")
are proved, not computed.

Keep `Finset` out of the kernel loop altogether when its elements come from `List.toFinset`: even
`∀ p ∈ blockFT 0, 13 ∈ p.1 ∨ True` (with `p.1` a `toFinset`) fails with kernel deep recursion, on CI and locally.
Compute on the lists as one `Bool` (`List.all`, `List.any`, `List.contains`, and set equality as
`∀ x, l.contains x == l'.contains x`), check it with `decide +kernel`, and move the result to the `Finset`
statement with `List.mem_toFinset` (P8: `blockFL`, `chk13B`, `chk_13L`, `not_bdF` in `Item23Conf.lean`). A
`Finset` built with `insert` (`{a, b, c}`) did not show the problem (`chk_13` in `Item23Sum.lean`). Probe a
suspect form in a scratch file first: the failure shows in seconds.

## 4. Never raise `maxRecDepth` to get past a kernel "deep recursion" error

On 2026-11-26 a check with `maxRecDepth 100000` grew to 55 GB; the operating system killed it together with the
desktop application. Reformulate the check (rules 2-3). Raising `maxHeartbeats` locally for a closed check is fine.

## 5. Measure before optimizing

- Time one file: `lake env lean File.lean` (no project-wide file check); wrap it in `/usr/bin/time -f "%M kB %e s"`.
- Split a slow computation into tiny `decide +kernel` lemmas (list length, one case, one iteration) in a scratch file
  and time each; the slow step is usually one definition, not the size of the loop.
- After switching branches, `lake build` first re-checks thousands of files (disk-bound, low CPU); that is not Lean.
- CI times per module: `gh run view <run> --log | grep "Built CFDLean"`.
- External kernels: see rule 9. A fast Lean build does not mean a fast comparator run.

## 6. Run Lean under a memory cap

```bash
LEAN_NUM_THREADS=2 systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 nice -n 19 lake build ...
```

One Lean process at a time on a shared machine. If a check hits the cap, only that process stops.

## 7. Put large closed checks in their own module

`lake` saves each finished module, so an interrupted build loses only the running module, and CI can build
independent modules in parallel (the JST1 P8 proofs, on their own branch, use `Item23Base`, `Item23Conf`,
`Item23Sum` and `Item23`).

## 8. Smaller pitfalls

- `Fin Kind.hex.n` is not syntactically `Fin 8`. Numerals at type `Fin Kind.hex.n` fail (`OfNat`), and `rw` can fail
  with a motive that is not type correct. State helper lemmas at `Fin 8`, write `@List.getD (Fin 8) …`, and combine
  with term-mode `Eq.trans`/`congrArg₂` instead of `rw`.
- Inside `first | … | …`, use `ring1`: `ring` does not fail when it cannot close the goal (it falls back to
  `ring_nf`), so `first` never tries the next branch.
- `congr` on a sum over a big index type can recurse very deeply; use `refine congrArg (fun z => …) ?_`.
- `decide` needs one decidable instance for the whole statement; very large statements can fail instance search.
  Split them into several lemmas.
- `norm_num` and `ring` do not evaluate a power with an exponent above 256 (`exponentiation.threshold`). For
  constants such as `2^1074`, rewrite them through one small unit instead (`2^-1074 = 2·2^-1075` by `zpow_add_one₀`)
  and prove the remaining linear fact in that unit (FP-1 `Controls.lean`).

## 9. Keep each closed check small for the external kernels

`lake comparator --paranoid` re-checks every proof with five external kernels (`leanchecker-paranoid`, `lean4lean`,
`nanoda`, `con-leche`, `con-ron`). They evaluate `decide +kernel` computations much more slowly than Lean's kernel,
and their memory grows with the work done in one declaration. Measured on JST1 (2026-11-27):

- `con-ron` needs about 0.1 GB per second of work in one declaration; the memory is freed after the declaration.
  A check that takes 55 s in `con-ron` peaked at 10.8 GB. The GitHub runner has 7.6 GB and the checkers run two
  workers, so two such checks at once swap, and `con-ron` ran for more than 4 h instead of 8 min.
- Lean's own speed is no guide: a module that builds in 20 s can hold a check that takes a minute and 10 GB in
  `con-ron`.
- Each `decide +kernel` call becomes its own auxiliary declaration (`thm._proof_1_1`, `_proof_1_2`, ...), so its
  memory is freed before the next one.

Rules:

- **Keep every closed check under about 10 s in `con-ron` (about 1 GB).** Split a large check into several
  declarations: one per cell, one per chunk of a list. `all_of_chunks` (`Proofs/Chunks.lean`) turns chunk lemmas
  `((L.drop (k * i)).take k).all f = true` back into `L.all f = true`. For a sum, prove one value per chunk and add
  the values (`intSL_append` in `Item22.lean`, `sum13_*` in `Item23Sum.lean`).
- **Remove a large shared subterm before you split.** Each piece computes it again. In P8, every face test used the
  boundary set `bdF` (a `biUnion` and `filter` over all cells). Checking only one of the 8 cells still took 33 s and
  5 GB, against 73 s and 10 GB for all 8. The fix was to stop using `bdF` in the computation (rule 3, and `mem_bdF`
  proves the set fact once by an ordinary proof).
- **Prefer lists to `Finset` in the computation.** Set equality of two short vertex lists as
  `p.all q.contains && q.all p.contains` (`sameL` in `Item23Conf.lean`), with a lemma to `toFinset` equality.
  P8 `chk_intF` went from 55 s and 10.8 GB to `intB_true` at 8 s and under 2.5 GB.
- **Write a long computed list out once.** A literal list in chunks (`hexL0` .. `hexL7` in `Item22.lean`) and one
  equality `tetsOf RefCell.hex = hexTL` by `decide +kernel` let the chunk lemmas run on fixed data. This alone
  saves little (13 %); it is what makes the chunking possible.
- `rfl` lemmas that tie a check to its fast form (rule 2) are cheap in the external kernels too.
- **Write no Mathlib division in a `decide +kernel` statement over `ℚ`.** `nanoda` must unfold Mathlib's field
  structure on `ℚ` to evaluate `1 / 2`, and does not finish. Measured on FP-1 (2026-12-03): the control
  `value (Float.ofBits 0x3FE0000000000000) = some (1 / 2)` ran more than 56 min in `nanoda` on CI (the other five
  kernels accepted in under a minute); the same check with `some ((2 : ℚ) ^ (-1 : ℤ))` takes 7 s, and the whole
  controls challenge went from a time-out to 181 s. Write a dyadic constant as a power of two, or as an integer
  times a power of two, in a computed statement. Division in a statement proved by an ordinary proof is fine.
- **A short proof can still be slow in export replay.** FloatLib's private `NativeBinary64.addComponents_same_equal`
  (a `rw` chain closed by `rfl`) checks in seconds during the build, but no external kernel finishes it from the
  export, so FP-1 avoids FloatLib's subtraction lemmas
  ([spike record](../benchmarks/fp-feasibility/build-record/fp1-spike/README.md)). When a dependency lemma times out
  in the comparator, bisect the exported set one declaration at a time and route around it.

How to measure, locally, in minutes:

```bash
B=~/.elan/toolchains/leanprover--lean4---v4.36.0/bin
lake build CFDLean.Verification.JST1Verify          # under the memory cap of rule 6
lake env $B/leanexport CFDLean.Verification.JST1Verify -- CFDLean.Verification.JST1Verify.p8_23_1 > /tmp/x.ndjson
/usr/bin/time -f "%e s, %M kB" $B/con-ron --progress=1 --jobs=1 /tmp/x.ndjson 2> ron.log
```

The export contains the named theorems and everything they use. With `--jobs=1`, the time between two
`con-ron: check` lines of `ron.log` is the check time of the second declaration, so sorting those gaps gives the
ranking. Do the same with `con-leche`. Measure the whole challenge
(`Challenges/JST1.comparator.json`, `theorem_names`) before and after a change, and add the `paranoid` label to the
PR for the run on CI hardware.

## 10. CI cost

The full build dominates the integration run (35 min before the change of rule 2, 11 min after). Integration CI
reuses the compiled modules of unchanged files from a build cache. Release verification builds from scratch and
re-checks every proof with five external checkers (`lake comparator --paranoid`), which repeats every closed
computation. Prefer the fast forms above for any new closed check.

## Materialize function-valued states between compiled stages

A stage can return an array of functions from component indices to values.
Constructing that array stores the functions. If the next stage reads a
component several times, each read can repeat the work captured by its
function. Across several stages, the repeated work can dominate the cost
even for small arrays.

Profile a complete trajectory first. If native successor reconstruction
dominates and stage consumers repeatedly read the same components, evaluate
each component once at the stage boundary and store the results in a
fixed-size vector. Subsequent reads index that vector. Preserve the tableau,
component order, and Float operation order. Prove the materialization is
pointwise equal to the original state before using it in a compiled
specialization.

The [Euler implementation](../CFDLean/Exec/E1/EulerInterval.lean) uses
`storeEuler`, `storeEuler_eq`, and the `@[csimp]` equality
`sharedEulerStep_compiled`. Use the
[E1E paired benchmark and reproduction commands](../reviews/KERNEL-UNIFY/E1E-Stage-Materialization.md)
as a template. Compare separately built executables on one runner, check
complete results including rejection prefixes, and measure repeated-stage
and single-stage cases. For E1E the optimized SSPRK3 checker used
0.673–0.691× the frozen production time across three native traces.

The [unified `fv1d` driver](../FV1DUnifiedDriver.lean) already materializes cell
components through `storeCells` after both FE and blend. Check the existing
stage boundaries before adding another copy. For a solver that only runs
Forward Euler, profile repeated timesteps and test whether avoiding
recomputation across steps offsets the cost of storing the components.


Interval checkers can reuse the same materialized stage. The
[WENO-JS5 interval backend](../CFDLean/Exec/FV/Contracts/HighOrderBinary64/WenoInterval.lean)
uses the indexed periodic advance to compute each reconstructed trace and
face transfer once per Euler instruction. The compiler equality preserves
the entire interval step, including its rounding order. Apply this route
when the same stage consumers read the same traces or transfers repeatedly,
and verify the emitted bounds and refusal locations alongside the timings.

## Keep fixed mesh data outside hot lookups

A function that returns `Fin n → Float` can compile to a partially applied
function that executes the whole body at each lookup. Inspect the generated
code when profiling shows repeated array allocation. For a uniform grid,
return the scalar width directly. For a graded grid, read the supplied width
array. [The periodic 1D driver](../FV1DUnifiedDriver.lean) proves that both
lookups agree with the original width field at every cell.

Keep numerical literals separate from mesh data. The [Cartesian WENO driver](../FV2Main.lean)
caches standard binary64 conversions of integer numerals through a compiler
equality. The table is independent of the mesh. Data computed from stencil
geometry must be refreshed when that geometry changes.

Share reconstructed traces between CFL and flux when both consume the same
stage state and mesh. The Cartesian WENO driver proves equality of the rate
and Forward Euler projections of its prepared stage. Check complete paired
runs for identical outputs and failed-stage diagnostics. Apply the same
pattern to another scheme when profiling shows that the work saved outweighs
the cost of retaining the traces.

The Cartesian Burgers interval checker passes materialized traces to the
face consumers and stores the face coefficients and cell rates in vectors.
Its earlier function-valued rate lookup recomputed the entire cell-rate
array for each inspected cell. The native checker profile showed GMP
arithmetic and allocation inside the repeated trace lift even on an
8 × 8 mesh. The stored stage data is recomputed for each FE input.
The trace equality and interval rate relation justify the same ordered
calculation and preserve the CFL cap.


The Euler line and Cartesian checkers also use materialized packed component
vectors while checking a stage. Returning an index function that repacks
all state components on each projection repeats allocation and interval
arithmetic. Retain the component vectors and the already checked raw WENO
side samples through the stage's flux and rate consumers. Refresh them
when the FE input changes. Euler pressure and speed enclosures remain
state dependent even on a fixed mesh.
