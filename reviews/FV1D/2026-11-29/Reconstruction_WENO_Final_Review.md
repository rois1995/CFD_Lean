# Final independent implementation review — shared 1D reconstruction and WENO

Reviewed baseline: `2a9fd68045d61b387dee853a3077cc56662ff6ea` (`develop`, after PR #89)  
Frozen/amended scope: `specifications/FV1D-WENO-reconstruction-proposal.md`  
Result map: `specifications/FV1D-WENO-reconstruction-results.json`

This review is source- and statement-level implementation review. It is distinct from Lean compilation,
comparator success, CI, and from the separate human/scientific review of trusted Burgers statements.

## Scope checked

The review covered U-C, U-M, U-W, G-P, G-I, G-S, B-F and B-3, including the shared oriented-trace
interface, the accepted MUSCL adapter, uniform WENO-JS5, graded/nonuniform WENO, exactness controls,
and Burgers reconstructed Forward Euler / SSPRK3 correspondence.

## Findings

### Oriented traces and ownership

`Reconstruction.traces U i` is consistently interpreted as the trace owned by cell `i` at its right face
followed by the trace owned by `next i` at its left face. `Reconstruction.step` evaluates one numerical flux
per oriented face and feeds that same face flux to the two adjacent updates through
`Nonuniform.update`. The width-weighted conservation theorem therefore depends only on the common
face-flux assembly, not on reconstruction-specific exactness or stability.

The MUSCL adapter is definitionally the accepted FVN reconstruction: its two returned states are
`Nonuniform.leftState` and `Nonuniform.rightState`, and `muscl_step` is `rfl`. No orientation or
owner/successor mismatch was found.

### Uniform WENO-JS5

The right-face candidate polynomials, Jiang–Shu smoothness indicators, ideal weights proportional to
`(1,6,3)`, positive regularization hypothesis, and squared inverse-smoothness weighting match the frozen
scope. The implementation requires strictly positive `ε`; this is exactly the hypothesis used by
`weight_pos` and removes zero-denominator ambiguity.

`wenoJS5` reverses both stencil traversal and data ownership for the successor's left trace. This is the
correct mirror operation for the opposite orientation. Periodic meshes shorter than five cells deliberately
repeat indices; the scope makes no distinct-stencil accuracy claim there.

`edge_quadratic` proves exact reconstruction of the endpoint value from exact unit-width cell averages of
a quadratic. `wenoJS5_constants` is a specialization of that exactness statement. These theorem statements
do not claim general fifth-order convergence.

The cited Jiang–Shu reference is appropriate for the uniform WENO-JS weighting and smoothness construction:
G.-S. Jiang and C.-W. Shu, *Journal of Computational Physics* 126 (1996), 202–228,
DOI 10.1006/jcph.1996.0130.

### Graded/nonuniform WENO

`GradedWeno.gather`, `candidate`, `ideal`, `blend`, and `edge` use coordinates scaled by the owning
cell width. Widths and means are reflected together for the opposite face. All theorem-level exactness
claims require positive widths where division is used.

`ideal_positive` establishes positivity of all three ideal weights for positive neighboring widths.
`edge_quadratic_graded` proves nonlinear WENO exactness only for quadratics (and therefore constants),
which is the correct frozen scope. `edge_uniform` reduces equal positive widths to the uniform WENO
formula exactly.

The cubic/quartic theorem `ideal_cubic_quartic` is correctly limited to `linearEdge`: it establishes the
degree-four reproduction obligation for the **linear ideal weights**, not for nonlinear WENO. This
distinction is essential and is correctly preserved in both the theorem and the scope text.

The immutable rational seam controls exercise both orientations on the frozen graded fixture and are
consistent with the same ownership/reflection convention.

### Burgers reconstructed execution

`burgersWenoStep_refines` identifies the real array stage with the graded mathematical reconstruction
step on the same positive-width periodic mesh. `burgersWenoSsprk3_refines` applies the reconstruction
again at every SSPRK3 stage before the convex combinations; it is not merely a one-stage reuse.

These results are exact-real correspondence statements. They make no machine-arithmetic error claim and
do not overlap E1/binary64.

## Mandatory changes

None.

No scientific or implementation defect was found that requires changing an algorithm, theorem type,
orientation convention, width hypothesis, or result-map binding.

## Non-blocking suggestions

- Keep the documentation wording that degree-four reproduction belongs to the linear ideal reconstruction,
  while nonlinear WENO is certified here only for quadratic/constant exactness.
- Keep the short-period repeated-index disclaimer close to any future accuracy discussion.
- If a future convergence-order result is added, freeze it separately rather than deriving it informally from
  these exact polynomial controls.

## Scope-pinned independent implementation verdict

**PASS / ACCEPT IMPLEMENTATION for U-C, U-M, U-W, G-P, G-I, G-S, B-F and B-3 at reviewed baseline
`2a9fd68045d61b387dee853a3077cc56662ff6ea`.**

The implemented statements match the frozen/amended scientific scope. This verdict is implementation
acceptance only; it does not constitute human approval of the separate trusted Burgers statements and does
not certify native binary64 arithmetic.
