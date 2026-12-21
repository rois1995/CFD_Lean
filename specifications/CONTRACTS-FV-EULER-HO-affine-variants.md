# F9 structured quadrilateral normalization and affine frame

Draft for independent R3 scope review after the first-order polygon
candidate is committed. Implements the two mandatory still-open keys
F9-QUAD-CHART-NORMALIZATION and F9-QUAD-AFFINE-ROTATION from the
independently frozen first-order amendment. No solver changes are
permitted for these keys before independent FREEZE.

## Existing consumers and applicable matrix

Read AffineChart.lean, BoundedTensorLift.lean, BoundedGeometricMUSCL.lean,
EulerBoundary/PhysicalCase, EulerHO/{PhysicalLift,PhysicalRun,Options,PhysicalReport},
the tested boundary rules and the compact projection. Existing tensor
MUSCL (all compatible limiter selectors including Barth–Jespersen) and
WENO-JS5 need a checked logical tensor line, sample nodes, physical area
and position. The Rusanov policies and F8 physical boundary rules
consume physical areas and states. Include copy-owner and compatible
physical-v2 in ordinary and compact stages. Include the 2D
physical-v2 spatial single-visit route where its existing limits
permit. The existing spatial selector excludes copy-owner.
Periodic graded, indexed legacy, F8-v1 and previously valid sheared
tensor paths keep their entry points and numerical order.

Cross each accepted geometry with the applicable source-derived
reconstruction, limiter, correction, stage/time and boundary axes.
Geometry variant receipts are separate from base shape counts. A
canonical vertex order does not cover cyclic or quarter-turn variant
records. F12 prerequisites remain solely the missing nonstructured
high-order chart and stencil providers.

## Geometry and native composition

First try the archived rectangular/sheared chart in its original
vertex order. Its accepted header, native Float expressions, site and
trace bytes may not change, except executable identity and corresponding
envelope hash. A separate chart view may cyclically normalize a cell
only after preserving oriented sides, incidences and owner samples.
Normalization must preserve the stored raw vertex sequence, solver
cell indices, face records and iteration. Verify a unique checked
common view on the actual mesh and reject uncovered/multiply occupied
logical cells. Compare canonical and cyclic initial states as actual
decoded words when testing bit-exact equality.

For a general checked parallelogram frame write physical x = o + A q
over the decoded rationals, with det(A) > 0. Check the inverse and the
permutation on actual raw vertices. Use a frame-normalized logical
tensor chart with exact matched coordinates and volumes
det(A)·Δq₁·Δq₂. The native solver still advances the original physical
states and uses the original oriented face areas and physical volumes.
For a physical outward area vector n, check logical area Aᵀ n/det(A).
This is a chart-side selector and geometric proof relation. Keep n
in the physical flux and CFL. Check orientation and face sample
correspondence, including physical-v2 midpoints and wall pressure.
Map Gauss/point nodes through the checked frame, with a fixed native
operation order for the new frame. Opposite cell sides use the same
regenerated physical sample points. Bind exact frame data to the
observed geometry and replay when the general provider is used.
The existing unframed route never evaluates the new matrix arithmetic.

For the bounded large spatial profile, reuse the exact logical quad
incidence checker and the rectangular tensor tiling witness.
Inverting the affine map transfers exact coverage, orientation and
closure. Keep the existing 128² geometry, 64 MiB input, per-profile
output, memory, time and regression limits. Do not impose the
4096-vertex general polygon guard on the tensor path. A conforming
but non-tensor quad partition retains the historical high-order refusal.

## Fidelity to the existing numerical reconstruction

Reuse TensorLift on the existing logical line sample groups.
Prove constant-Jacobian volume and face moment correspondence under
the selected affine map for both directions and transverse quadrature.
Prove the logical widths supply the normalized stencils and weighted
mean identities, including one-sided closure. The geometric MUSCL
gradient and its projected increments use the affine covector identity
⟨A⁻ᵀ g, A v⟩ = ⟨g, v⟩. The same component extrema and common factor
then apply to both logical endpoint groups. Keep distinct the proof
on the real and rational mappings and the exact binary64 evidence
for the executed operations.

A dyadic scaled-rotation frame with columns (3/4, 1) and (-1, 3/4)
has positive dyadic determinant and exact dyadic vertices for a
dyadic logical grid. Compare affine node values and moments with
an independent rational oracle. Use nonconstant physical states,
including both velocity components and an open/far-field patch,
and a separate slip wall case. Test both MUSCL and WENO with a
change in applied high-order face data. Test the Barth–Jespersen
alternative with independently recovered physical gradients and
the EPO stage budget where applicable. Require exact parity for
pure relabeling on fixed identical decoded states. On mapped
physical variants require independently verified transfers,
input states, clocks, volumes, rates and signed patch accounting
using the actual mapped data. Fix tolerance, refinement levels,
active-transfer criterion and adverse budget outcomes before FREEZE.

Discriminating negative controls: shared corner displacement with
volumes and areas recomputed keeps polygon geometry valid while
breaking the exact tensor chart. A custom face sign mutation must
be refused. A vertex-order metadata or frame mutation in a rehashed
trace must be rejected on replay. A different prescribed midpoint
must fail before the wrong boundary data enters a stage. Continue
the original high-order nonstructured refusals for triangles,
mixed and nonaffine shapes. Keep prior 96-case quad parity and
the F6–F8 and F9 numerical acceptance controls.

## Source crosswalk and fixture sizing

Wu's [EPO preprint](https://arxiv.org/abs/2604.00301), §8.2 and
Theorems 8.5 and 8.7, supplies the rectangular slice-decomposition
obligations. Section 8.3's separate triangular quadrature reinforces
the need for a proved geometry provider. Transfer only the slice
identity and positive nodal weights with their exact checked Jacobians,
signed physical face areas and facewise hypotheses. The production
proof must establish its budgets for every native stage it claims.

[Implementation and Validation of Semi-Implicit WENO Schemes Using OpenFOAM](https://www.mdpi.com/2079-3197/6/1/6)
provides a reference-space affine reconstruction precedent. Here the
existing dimension-by-dimension reconstruction and its basis
equivalence must supply the actual proof and dispatch witnesses.
The newer [Hermite WENO remapping preprint](https://arxiv.org/abs/2612.01124)
and [mixed polygon WENO study](https://doi.org/10.1002/num.70094) use
their own reconstruction and mesh hypotheses. The existing provider
remains the method for this fixed tensor-chart amendment.

The deterministic sizing generator f09-affine-variant-fixtures.py
uses the already installed smooth contact fixture family on an 8×8
square. It supplies explicit cyclic vertex labels, a physical
quarter-turn and the dyadic oblique matrix. The physical momentum
and position data are transformed together with areas, volumes and
the boundary sample functions. The precursor comparison records
present supported and refused routes before any chart extension.
Baseline measurements do not substitute for the later frozen binary
or the order witnesses. Compile a separate benchmark with nonconstant
pressure and slip/open patch samples for independent signed transfer
checks under the four face-speed policies.

## Changes following the read-only preflight

The preflight at source 65c39e93, session
01a297b5-61bb-78c2-83c4-cc42620d5ada, is diagnostic. The stored
tool log SHA-256 is
37d718a8d386a1e836e56308a9723484209cd28a1b68dc3e86e542e5e14cc307.
Independently verify these amendments with the required Opus model
on the final draft before recording FREEZE.

### Provider disposition and ordering

Open the provider in the indexed F9 header, before the quadrilateral
`IsShearedCell` restriction rejects the target inputs. Select only on
bounded raw quad records and the literal requested high-order
reconstruction with a permitted F9 indexed evidence profile and
boundary provider. Also select the same checked tensor provider for
literal first order with indexed physical-v2, the spatial evidence
profile and one prescribed positive FE visit. That spatial extension
uses the shared witness's ordered physical occurrences and physical
volumes to supply the existing `indexedMidpoint` site factory, at
the exact physical midpoint of each raw side with a single weight-one
sample. Match any prescribed boundary center to that midpoint. The
first-order spatial reference makes no transverse sample and uses
the existing first-order transfer and scatter. Ordinary and compact
first order keeps its existing providers and limits. Preserve the
existing scheme validation and subsequent stage-selector order. A positive area, a simple oriented
quad and checked physical records remain required. Do not retry
an invalid legacy volume, incidence or patch through an alternate
frame. The legacy compatible shape recognizes the old path before
any new arithmetic. Cyclic relabeling of a legacy-compatible mesh
first attempts the four cyclic permutations to recover its unique
`IsShearedCell`-ordered view and original inferred chart, preserving
the Float branch and avoiding re-evaluation of initialized states.
Any failed legacy data check after such a match has the historical
refusal precedence. For a genuinely unframed quad candidate, choose
the lexicographically least physical vertex of cell 0 as origin.
Its following and preceding cycle neighbors define the two basis
columns. The determinant must be positive. Using the exact inverse,
cycle each logical cell to the checked low-column/low-row vertex,
and prove its oriented ordered edges map to the corresponding
original edges. Check exactly one cell in each logical tensor box.
A nonstructured request still refuses rather than selecting a
different reconstruction.

For every physical incidence require the full mapped area, not just
its normal sign, to match the logical oriented edge. Use transpose
and determinant once on exact geometry. Exact vertex volume and
reverse endpoints must satisfy the chart partition and closure.
Bind prescribed physical sample points to the exact original
midpoints and the frame image of logical samples. Retain the old
face order (internal IDs and external patch records) after projection.

### Complete applicable census and evidence

The source has eight high-order reconstruction/limiter modes,
four correction modes, nine physical/exterior branch dispositions
including copy-owner, four speed policies, three tableaux and four
time schedules. A complete common indexed variant subfamily has
13,824 selector keys per ordinary/compact evidence pair before
premise-specific exclusions. Preserve variant identity separately
from base geometry key. Distinguish rectangular and sheared cyclic
relabeled and physical quarter-turned instances where compatible,
and the oblique general frame. Include uniform and graded tensor
charts. Treat the independent positive-coverage count and the
native refusal/budget-control counterexamples as different evidence.
A direct-law policy control must actually reach an interior or
state-providing face to distinguish the policy. Empty two-state
domains remain explicit. For the physical-v2 prescribed FE spatial
slice, record the separate command, scheme, profile and applicability
from actual dispatch. Reconcile this slice in the two result rows.
CI must still discover an omitted compatible variant if its ID is
deleted from both the stated and executed lists.

For a new frame, bind origin, matrix, determinant and the relation
between raw vertex order and logical sides to the full trace.
Ordinary replay derives them from case geometry and verifies the
complete regenerated stage and meaningful frame fields. The compact
visit digest covers the new fields used by the observer, with
equivalent complete ordinary expansion. Preserve the exact old
quad report normalization test, including all 96 old installed rows.
For two raw permutations with the same physical data, retain each
case and mesh identity and separately compare actual initialized
and updated states, all stage clocks, samples, coefficients, transfer
words and patch ledger terms under the checked incidence mapping.
For physical rotation, compare independent normalized analytical
relations and direct flux/entropy oracle outputs. No assumption
of componentwise limiting commuting with rotated momentum enters
the statement.

### Norms, budgets and paired controls to freeze

Reuse the frozen 16, 32, 64, 128 spatial refinement levels and
the existing MUSCL interior/boundary slope floors 1.75/1.5 and
WENO-JS5 floors 3.5/3.0. Preserve the existing interior activity
criterion above 90 percent and comparison tolerance 2^-40 on the
decoded transfer magnitude scale. The smallest resolved residual
remains 2^-40. For an exact similarity x=o+sR q use transported
density cell averages in q and compare physical density residuals
at the corresponding cell volumes. Express reference time through
t_phys/s and derivatives by 1/s. For pure relabeling, require
exact native words under equal initial words and applicable
physical data. For mapped quadrature positions use the exact
decoded affine node data and existing 2^-40 scaled comparison;
verify raw means and Jensen deficit independently using the actual
recorded reference volumes and nodes. Closed-form rotated gas
states use rounded physical momenta. Check the actual pressure,
not a rounded analytic expectation. The supplementary slip and
open controls keep the already frozen independent direct transfer
tolerance rather than changing the pressure, velocity or energy
convention to fit a result.

Set the same 600-second / 4 GiB no swap per short paired control,
and 3,600-second / 8 GiB no swap separately for spatial capture
and replay. Keep the 64 MiB input cap and actual persisted 384 MiB
including LF for spatial. Apply the 16,384-cell guard before
expensive chart evaluation, and 128 cells per verified chart axis
before stencil allocation. Require an admissible 16² physical-v2
ordinary/spatial overlap and an axis-only 129×127 refusal.
Reuse the frozen 32²/64² allocation projection on final larger
runs. For native mapping check finite rounded positions, widths,
frame data and gradient solve, preserving positivity of widths
and noncollapse of distinct logical nodes. Report input invalid,
resource refusal and inconclusive numeric bounds separately.

The wrong-chart control moves a shared vertex of a conforming
mesh by a dyadic amount and recomputes positive volumes, ordered
face areas and exact physical midpoints. Independently validate the
same geometry with first order before requiring the higher-order
chart refusal. Mutation controls isolate a sign, direct physical
midpoint and frame data with an otherwise valid mesh. Exercise
both directional traces, uniform and graded normal widths,
nonconstant pressure, active wall and open branches, stage-time
far-field samples, and the SV25 momentum-only outlet term. Reuse
the known competing-face strict blend case and EPO budget failures
with a verified geometry witness. Preserve the frozen strict
blend spatial witness and its recorded failure.

### Exact paired wall, open and wrong-chart inputs for review

The supplementary sizing generator `f09-affine-boundary-fixtures.py`
SHA-256 `dbac2dce866bbff265e2919ea1e2e0c1bb8b6955978355d6be0ec61390829079`
fixes the 90 input bytes in `affine-boundary-fixtures-v2.sha.json`.
The manifest SHA-256 is
`bcf72ff536c627129d87527f5c192e808df9ee798442cd6b5e672a61c50c4179`.
These are five geometry dispositions, three boundary cases, three
reconstruction orders and two report kinds. The oblique and wrong-chart
cases use the fixed nonuniform 5×5 tensor spacing from the earlier
campaign. The only wrong-chart deformation shifts the original shared
vertex (3/8, 3/8) horizontally by 1/64 before mapping. Areas, cell
volumes, prescribed boundary sample positions and neighbor occurrences
are recomputed from the oriented coordinates using exact rationals.
For these fixtures, compare mapped volumes and integrated transfers at
both incidences independently. At a wall require zero mass and energy
transport and the pressure force. At the subsonic outlet use the
prescribed pressure only in momentum. Store the far-field sample clock
and the conditional checks in both stage formats. Distinct from their
companion first-order paths, damaged high-order charts must still refuse.

Predecessor `fv2d` SHA-256
`d2e61ec11a309497769c204e4bd792b799df3c9e23a09b3ee0568f2e53f452a5`
replayed all 30 first-order inputs. Canonical high-order far-field with
stage checking ran in both formats. The eight canonical wall and
subsonic high-order endpoint-policy variants in the manifest refuse
`positive-entropy-defect` on an interior face, on the recorded FE label
1 or 3. Preserve these adverse cases separately. They do not prove a
chart refusal or completion of the full case. The other 48 high-order
noncanonical inputs stop at the current chart guard. Full sizing log
SHA-256 `627aec5929003881d3648723cf400bd165d2682cb32345caa905961357814262`.

The paired legacy-speed/raw reconstruction dataset removes only
`scheme.correction` and `scheme.rusanov_speed` from the exact 60
high-order cases above. Its recorded input hashes and outputs are in
`affine-boundary-raw-v1-sizing.jsonl`, SHA-256
`9548267f291047a808ebd0c2b810cdb0cd1690de231e143381fea5c1d9504074`.
The predecessor captured and verified all 12 canonical raw cases, with
48 chart guard refusals. Use this dataset to isolate actual configured
boundary flux and mapped stage geometry from the independent facewise
entropy criterion. It is an observation subset. It does not discharge
EPO, strict blend, positive wave-bound or positive greedy obligations.
Retain all original conditions and separately exercise passing
premise-satisfying states under those choices. Accept no fallback from
an explicitly checked route to this raw diagnosis.

### Lean binding crosswalk for the new exact premises

Keep the accepted `AffineChart.physical_project`,
`AffineChart.checkCell_vertices` and `AffineChart.interiorSide_commonPoint`
readable on their original shear chart. The general frame feeds the
same logical box checker and tensor lift after applying its verified
inverse. The common physical-node obligation is the existing logical
common-point equation transported through the same map for both
incidences. For a raw cyclic input, prove the normalized corners identify
precisely the old oriented raw edge set, including reversed interior
partners. Bind physical outward area via `EulerBoundary.Edge.outward`
and raw volumes via `quadVolume`. The new exact identities are the
2×2 inverse under positive determinant, cofactor transformation of
`Edge.outward`, translation cancellation and determinant scaling of the
signed `quadVolume`. Apply `checkedGeometry_incidentEdges` on the checked
normalized view and transport its incidence witnesses. On the extended
bound keep the documented tiling proof via inverse mapping. If using the
polygon checker for small controls, `polygon_geometry_sound` provides
positive volumes, raw edge closure and the incidence bijection. Do not
require bounded polygon admission for the large tensor path.

The unstructured checker, the chart provider and the source of the
normal or transverse quadrature stay distinct shared components.
`TensorLift.prepare` and the existing bounded endpoint and subcell
proofs consume the ordered positive logical widths. For the new general
frame use logical `shear = 0` in that lift, and evaluate physical site
points and areas through the separately checked frame. Preserve the
original pure shear calculation before any generalized branch. Store
the inverse and normalized incidence projection in the new geometry
witness. A force or metric statement is in physical coordinates on the
same geometry, never on a reconstructed alternative mesh.

### Exact spatial and review checkpoint

Review source `cdfd08943231dfa9106ecf4fadd3045ff667f47d`, tree
`39f4a1cd6298a4c34a90bf033811b59548878f3c`, over audited develop
`613ff99af464d836fc80233e1d79e3c9beba3ca9`. The ordered digest manifest
`affine-spatial-fixtures-v1.sha.json` has SHA-256
`d75bd11e0b93333b564a05b25f66105abdbe747b517257238f427758b1b4ce0c`.
It binds the 16×16 canonical/oblique MUSCL and WENO EPO stage/spatial
pairs and the 129×127 canonical/oblique spatial axis controls.
Generator `f09-affine-spatial-fixtures.py` SHA-256
`63c84b3f20adfa1afe3b0aab513731abf4bab97189f4ddec44e537e5fc3a2acd`.
The 129×127 inputs have 16,383 cells and exactly dyadic physical coordinates
and areas. Their only intended post-chart resource violation is the axis
length, independently of total volumes. Retain the preexisting spatial
and ordinary report caps and record canonical/oblique controls outside
source.

Owner steering on 2026-12-21 UTC authorizes `codex-poli` Sol 6.2 medium
for independent reviews while Opus via `claude-poli` is unavailable.
The review remains in a separate clean checkout, with a fresh session,
exact draft digest, model and effort, explicit result and no author
judgment. This conditional fallback changes the reviewer availability
rule only. The existing Opus component and initial F9 FREEZE records
remain authoritative for their exact candidates.

## Revision 4 · Closing the four scope findings

### Exact variant IDs and independent coverage

Each finite test class has the key
`base.spacing.frame.cycle|euler.geometry.shape.branch.rusanov.reconstruction.limiter.correction.speed.tableau.schedule.evidence`.
The suffix follows the existing provider census. Its geometry and
shape fields come from the independently checked canonical companion.
Determine the copy-owner versus physical prefix from the bound
boundary provider; the base is the companion's exact indexed shape.
The scheme, realized branch at a node, applied speed, integrator,
schedule and profile all come from verified execution. An oblique
image of a rectangular companion uses `indexed-rectangular.rectangle`
in the variant suffix even if the existing physical shape check
reports `indexed-sheared.sheared-quad`. The latter remains visible
and retains its existing meaning in the base census. At the variant
join, require equality of the independently reconstructed geometry
relation and all other fields from the actual replayed selector. The
first four fields are independently verified geometry evidence. Bases
are `rectangular` and `sheared`. Widths are `uniform` or `graded` on the
canonical tensor companion. Frames are `identity`, `quarter-turn`
(`x=−q₂, y=q₁`) and `oblique` (`x=3q₁/4−q₂, y=q₁+3q₂/4`), each
applied to the physical canonical companion, with the origin fixed
at `(0,0)`. The unrotated sheared companion uses `x=q₁+q₂/4,y=q₂`.
Cross each with `ordered` or the explicit per-cell `cyclic` shift
`i mod 4` after the physical transformation. The four identity-ordered
classes are historical baseline regression controls. The other twenty
classes are unique test obligations. The uniform compact positive
fixtures have dyadic widths. The graded members use the predetermined
`(0,3/16,6/16,10/16,13/16,1)` coordinates in both directions. Use
valid widths and complete matching declared incidences on every case.
Those finite predicates exercise independent ordering and frame
axes. The proof covers all admissible positive-determinant frames and
cyclic starting labels, not only the listed rational examples.

The `f09-affine-expected-keys.py` audit SHA-256 is
`c91315b7b34ee023f498d5e3d697eaf4b83dbd4502da3ec566cf409f47c0769e`.
Its test receipt `f09-affine-expected-keys-v2.json` SHA-256 is
`d8cc05ab7c43189fa57f2c9bc5bb87066d9c5b516a0a9a09d65eefe53d770867`.
The exact checkpoint census has 276,480 ordinary high-order variant IDs,
276,480 compact high-order variant IDs and 21,120 spatial IDs across
the twenty classes. The spatial slice includes 640 first-order
variant references on the checked tensor provider. Ordinary/compact
first order keeps its existing successful polygon or old quad route.
The spatial checked general tensor provider is required for the
first-order paired large references and does not admit a nonstructured
polygon. Only prescribed FE and physical-v2 generate spatial keys.
An independently frozen later correction adds its own source-derived
slice at every applicable variant before F9 acceptance.

For observations bind each decoded case and executed report to the
same installed binary and exact source revision. Bind the canonical
companion input SHA. By independent decoding recompute transformed
ordered cell vertices, cyclic label offsets, physical area and volume,
raw directed incidences, physical midpoint, patch and frame provenance.
The test ID is the proved relation to this companion. A generic square
can have several coordinate descriptions, so the geometry does not
assert an absolute rotation history without the bound companion.
Require actual execution and native replay on the selected evidence
profile. Verify the three profile-specific sets and test complete joint
keys, rather than accepting a projected axis list for these variants.
Fail on both `expected − declared` and `expected − verified`.
Test the actual observation gate with the oblique image of the
rectangular subsonic MUSCL/check compact companion in the pinned
v5 supplemental manifest. Check that the input proof reads a
rectangular companion and a sheared physical shape, and that replay
observes the subsonic-inflow tuple with the exact installed case,
profile, scheme and speed. Delete that checked rectangular-companion
joint ID from declared rows and actual verified observations. The
real CI gate must produce both missing-set outputs. Supplying the
sheared physical suffix under the rectangular variant must also fail.
The independent expected-set generator separately checks deletion
from its own two inputs. Refusals such as invalid chart, axis scope and broken
boundary are checked and recorded separately with their genuine status.
Use separate profile and variant shards with a common installation
artifact bound to its digests. Record census size, time and memory per
shard. Partial matrices and resource exhaustion stay visibly open.

### Shared ordered witness and routing

Introduce one checked tensor witness on the physical case header for
F9 indexed tensor geometry. It has a recovered logical `AffineChart`,
an optional physical frame (none denotes the established arithmetic
path), the exact raw and normalized side relation, and one ordered
interior/exterior incidence projection. An old-ordered case detected
by the original `IsShearedCell` predicate uses the old validator at
once. Any later old-path failure retains its original error and is
not retried through another frame. For unordered-but-cyclic legacy
shapes, recover the unique old-compatible cycle on each cell and
check the same old chart, areas, patch data and incidence partition.
The native sample arithmetic for that normalized old chart retains
its old ordering. Retain the raw record order and vertex words as
source identity. A genuine nonlegacy frame uses the agreed exact
anchor rule from the lexicographically least physical corner of cell
zero and its forward and backward cycle neighbors. Use that single
positive frame for all cells and run the existing checker on the
logical mesh. Any further refusal is final for this route. Keep raw
schema, finite quantities, index cap and selector parsing at their
specified points before applying numerical stages.

For each cell let `π_i(k)=(k+r_i) mod 4` be the checked normalized
corner-to-raw permutation. Apply the exact inverse to every
`raw[i][π_i(k)]`. Prove these logical corners are the recorded
positive tensor box in standard order and that each box is used once.
Build the logical `Mesh2D.Mesh` on the identical owner/neighbor labels
and original face iteration order. Use `V_q=V_x/J`, `A_q=Aᵀ A_x/J`
and `q_b=A⁻¹(x_b−o)` for every decoded prescribed boundary sample.
Use `CheckedGeometry` on this logical mesh and normalized exact
vertices, which satisfy its `IsShearedCell` premise. Prove the same
exact geometry check commutes with the inverse frame for orientation,
area, midpoint, positive volume and complete side coverage. For every
original interior record map its owner occurrence to the exact raw
side `π_owner(k)` and its neighbor to the opposite directed raw edge
using `π_neighbor`. For every exterior record map to its unique raw
side and original patch. Positivity and closure transport to the
physical mesh through the cofactor and determinant identities. The
projection declares an ordered bijection with all raw side occurrences,
with neither a new face index nor an alternative incidence loop.
This check uses the existing hashed incidence checker, together with
the checked rectangular logical tiling. It avoids the bounded general
polygon checker on a large structured tensor path.

Use the logical site axis and logical transverse coordinate increasing
from its lower endpoint. For left/right tensor sides, transverse order
is increasing logical row coordinate. For bottom/top sides it is
increasing logical column coordinate. For a raw edge, compare its raw
oriented endpoints through `π_i` with this transverse order. Map site
ordinal `j` unchanged if it follows that order and to `q−1−j` if it
runs in the opposite direction. Both incidences dispatch the same
physical point for the same common site. This fixes ordering even if
the chosen logical frame reverses or swaps the physical axes relative
to the canonical companion. Uniqueness is defined relative to the
chosen frame convention and the checked incidence identities.

| Result | Required premise, binding and executable configuration |
| --- | --- |
| `F9-QUAD-CHART-NORMALIZATION` | Cyclic, orientation-preserving raw corner relabeling, complete unique logical tensor chart, exact physically compatible area and midpoint records. New bindings prove logical chart equivalence, raw incidence partition preservation and site ordinal transport. Cover `fv2d` copy-owner and physical-v2 ordinary/compact reconstructed execution and physical-v2 prescribed FE spatial, including matched first order. Under the same input words require native cycle parity after the exact incidence mapping. |
| `F9-QUAD-AFFINE-ROTATION` | Checked nonsingular common affine frame with positive determinant, normalized positive tensor widths, full transformed face measures and complete directed matched records. New bindings prove the inverse, cofactor and volume equations, common face node, positive normalized moments and the geometric MUSCL covector relation. Cover those same executable profiles, full physical flux and CFL, actual stage clocks and the physical boundary laws. General non-tensor high order remains F12. |

Bind the existing closure and edge theorems plus named new Lean
statements for `affine_quad_area_map`, `affine_quad_volume`,
`affine_chart_partition`, `affine_chart_common_point`,
`affine_sample_moment_transport` and `affine_barth_jespersen_projection`
to the two result rows from their checked witnesses. The statements
include exact volumes, incidences and selected chart site, together
with positive determinant and matching opposite orientation. The
catalogue and `roadmap/CURRENT.md` record proof and installed levels.

### Native arithmetic, rates and signed boundary controls

On the ordinary high-order directional, geometric and WENO factories
and the spatial chart preparation, use the same checked chart witness.
Compute native logical coordinates by the established tensor points,
with `lo/hi` exact rationals, `physicalFloat` converting the exact
midpoint and width, and `midpoint + ξ*width` in that operation order.
For the new physical-frame branch convert the exact origin and basis
entries once with `physicalFloat`. Per component use `(o + a*q₁) + b*q₂`
with ordinary multiply and add. Preserve that order and the actual
rounded stage positions and guard against nonfinite data and distinct
logical nodes collapsing in physical words. The established unframed
and normalized-old sites never evaluate the general map.

Apply the cofactor exactly once to check the full face vector. Keep
that original physical vector in every numerical transfer and every
area-weighted coefficient. Its measure is already part of the vector.
Apply dimensionless quadrature factors once. Select the face rate
from the maximum at its actual nodes and use `V_x` in the update,
CFL, and cell and EPO budget. The registered EPO pair, opposite scalar
weights, admissibility and subcell conditions retain their actual
checks. For transverse quadrature, exact rational geometry transport
and real Gauss moments are separate from approximate decoded Gauss
word evaluation. Preserve their documented interval and word bounds.

The affine basis covectors transform the geometric Barth–Jespersen
solve and deviations. With `g_q=Aᵀ g_x`, dot products of the shared
physical sample displacements and face offsets agree with the
logical ones, and the same cellwise extrema and factor apply. The
implementation uses the same logical geometric MUSCL solve at
`shear=0` in a general checked frame. Independently solve the physical
gradient from the exact mapped displacements and compare its resulting
native trace within the accepted sampled-word tolerance. Do not rely
on rotation invariance of componentwise slope limiting in physical
momentum coordinates. WENO uses its accepted exact normalized
moment and one-sided extension identities with logical normal and
transverse widths. Pullback and constant Jacobian account for cell
averages, and the cofactor accounts for interface measure.

At each actual patch site and tableau clock compare realized face
transfers with the established F8 reference at
`2^-44*(1+|F_reference|)` componentwise. This is separate from the
`2^-40` activity comparison. Check wall zero mass and energy, the
reflected pressure formula and allowed effective pressure, and four
open branches with the actual physical normal. Vary only the
subsonic prescribed outlet pressure and verify that it enters only
momentum while the owner pressure remains in energy. Carry the
chosen and applied transfer and its actual signed patch contribution
through the strict blend and both replay formats. Mutate the
reported world position, site ordinal, raw occurrence, plan time,
pressure and a normal to distinguish these controls.

### Mapped four-level resource and accuracy controls

The exact generator `f09-affine-refinement-fixtures.py` SHA-256
`c0c65b3d0c13fadc5aca94331c35646420a596b4518f29b5b241c00c43e2f887`
creates the ordered 72-case SHA manifest
`affine-refinement-fixtures-v1.sha.json` with SHA-256
`19ade630696c86e7d050ad6815c54099eb23d3e856373108f9ed6b41b01180f5`.
For each grid `16,32,64,128` in each direction and frame, use the
existing exact cell-average contact in logical coordinates, physical
pressure one and velocity `A(1/4,1/4)/(5/4)`. Use the source FE visit
`dt=1/(64*N)` and the existing actual guard. The two maps are the
similarity `A=(3/4,-1;1,3/4)` and the nonsimilarity
`A=(3/4,-13/16;1,1)` obtained by applying the same rotation-scale
to the sheared companion. Their determinant is `25/16`. The exact
physical density reference is the transported contact in
`q=A⁻¹x`, with `t_q=t/(5/4)` and derivative scaled by `4/5`.
For the nonsimilarity this is justified directly by the constant
physical velocity advection of density and the constant pressure
Euler contact equations. No invariance for a general Euler flow
under such a map is assumed. The independent physical normal flux,
wall, admissibility and signed entropy checks use the actual mapped
data. No shape is graded against an unrotated velocity or rate.

The 72 files bind one separately executed first-order reference and
raw, check, EPO and strict blend for each high-order reconstruction,
per grid and frame. Candidate and first order share physical geometry
and exact initial word arrays. On decoded physical volumes form the
actual signed density residual `−Σ_f σ_if F_f^ρ/V_i` and compare at
`t=0` with the independent analytic cell-average time derivative.
Use the volume-weighted regional L1 divided by the verified region
volume. Region membership uses normalized logical cell indices. The
first two layers on every side form the boundary band. Require
strictly decreasing finest-three errors above `2^-40`, MUSCL floors
`1.75/1.5` and WENO floors `3.5/3.0`, and more than 90 percent of
all finest-grid interior faces changed versus the separately
verified physical first-order reference at the original scaled
`2^-40` comparison. `spatial_row` for legacy square inputs retains
its old volume and identity check. A parallel mapped oracle with
these physical volumes, transformed analytic density and normalized
regions supplies the additional controls, sharing the existing error
and activity formula. For both frames, methods and each permitted mapped allocation, a
first-order reference and a raw candidate must capture and replay.
Compute the raw residual, activity and order as diagnostics. EPO
must capture and replay and pass both order floors, the decreasing
finest-three condition and the strict activity floor at the finest
grid, for both frames and reconstructions. The mapped smooth check
route must attempt capture and replay at every permissible grid.
A verified signed entropy refusal `positive-entropy-defect` or
`entropy-budget-exceeded` is a diagnostic on this smooth family
and must bind the actual stage and reproduced cell witness.
Successful check visits contribute residual and activity measurements.
The mapped smooth strict route must run against its unchanged
budget, attempting capture and replay at every permissible grid,
and preserve the final factors, activity and actual denial reasons.
A successful strict trace is graded and its missed smooth gate recorded.
A signed entropy refusal is accepted as a measured diagnostic only
with the same independently validated reason. A first-order mapped
reference, raw or EPO refusal, an unexpected checked or strict
refusal, and any resource loss remain open. No smooth diagnostic
closes an owed positive selector key. The original signed tangent
strict-blend incompatibility and exact control remain mandatory.
Require the independent oracle's failed certified-high activity
verdict on the original smooth strict contact and preserve that
witness separately from success keys. The twenty-class positive
matrix uses compact, suitable positive bounded controls for checked
and strict cases; do not substitute a smooth empirical refusal.
The authorized new blend, when independently frozen, uses these
same fixed data with only the requested correction changed. It
keeps its independently frozen order/activity and acceptance gates.

For every spatial allocation capture and replay separately and use
all four upper time and memory projections under the existing
32²/64² rule, including the larger linear or fitted exponent and
strict 90 percent cap. Attempt 128² only under that frozen rule.
Preserve the 16² ordinary/spatial overlap and 129×127 axis-only
refusal in the staged exact manifest, with the same binary identity,
physical data and separate output caps. Collect ordinary compact
coverage beyond the mapped spatial witnesses. A failed minimum or
resource-limited required case stays open with its actual cause.

## Revision 5 · Complementary exact gate controls

The additive generator `f09-affine-scope-controls-v5.py` has SHA-256
`92403c7d747e6d923d736b8ee7c1ad305d4fe384c46dc10ca69d766ef9735187`.
Its ordered manifest `affine-scope-controls-v5.sha.json` has SHA-256
`7b2b3c282d14b4397408d327b750b120b21f6f1cb3736e0d12b34017d9a6f778`.
Keep the earlier manifests as separate witnesses. The 150 new cases
include six exact first-order controls: canonical and oblique 16²
ordinary/spatial overlap and canonical and oblique 129×127 axis
overflow. On overlap require exit 0 capture/replay in both profiles,
physical equality of actual input words, clocks, reconstructed
midpoint reference state, oriented transfers and residuals under the
inherited site comparison scale. Both spatial axis cases must exit 4
with `f9-spatial-chart-scope`; no ordinary or volume-limit label can
discharge that control. Spatial must reach the shared witness before
that axis decision.

The 144 boundary witnesses are the product of canonical, quarter-turn
and oblique frames, two reconstructions, checked, EPO and strict blend,
and ordinary or compact, with each of four fixed branch families.
Require capture and replay at exit 0, with actual pressure wall,
reflected wall, subsonic inflow/outflow or supersonic inflow/outflow,
as named by the case, plus the active symmetry patches. Verify physical
F8 branch and full transfer at every sampled point, mass and energy
zero on walls, the pressure force, and exact clock and case identity.
The static state exercises both wall laws. The open controls impose
uniform matching inflow and owner flow, so no claimed penalty on
active limiting follows from these controls; the nonconstant pressure
mutation and timed far-field manifests remain separate requirements.
Verify checked/EPO/strict choice and exercised endpoints from the
replay, even if a constant state leaves the reconstructed flux equal
to the low-order flux. The combined physical proof continues to
require the separate nonconstant contributors, tampered pressure,
and normal or site mutations above. Use exact manifest keys and SHA
rather than replacing an unfulfilled fixture or adjusting its data.
