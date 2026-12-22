# F9 checked first-order indexed geometry amendment, revision 6

This amendment follows the independent VERIFIED_GAP diagnostic and
addresses the 12 mandatory scope findings in Opus session
cc6dee2e-00b7-453b-a05a-cdf18d83bed1, which reviewed v3
b4ef001003f2007643f25ad21aedbfec87813b2f57181abc5606fe7bafc1adae.
The private review has SHA-256
d3a10ad5ba83f34702785a1796cfaaaeaeaa42900ab114e3c405a52cd97bd39a.
Revision 5 resolves M1–M6 of the v4 review in Opus session
001b502f-d604-48cd-88ae-60197ec870a3. The superseded copy-owner-only
route would omit compatible physical
first-order stages. This revision brings those stages into the same
geometry provider and requires their installed execution. No new
geometry path may be implemented before independent FREEZE.
Revision 6 dispositions N1–N5 in Opus session
a1324ab4-3cd6-4cc1-8c59-d0b2344e0559. The private verdict SHA-256 is
1232bdb45f7d67fb10cf353f7ef4afe8dad68472e8c1970efe4253e641a76faa.
Use the full owner R3 document at the separate delivery checkout,
and retain its independent applicability and numerical acceptance rules.


## Provider and selector disposition

At first order every face sample is its adjacent cell mean. The
existing two-state Rusanov policies and the F8 direct and exterior
boundary rules receive oriented areas, local states and where needed
physical sample points and times. They do not consume a quadrilateral
chart. The shared boundary midpoint and exact area checks can provide
their requirements on a polygon. Amend the future-geometry paragraph
of the F9 proposal to move the 768 compatible physical first-order
keys on triangular and nonaffine geometries to this F9 provider.
Add 48 mixed copy-owner and 384 mixed physical first-order keys.
The first-order polygon matrix therefore has 1296 keys: 144
copy-owner and 1152 physical-v2, calculated for the three shapes
with four speed modes, three tableaux and four schedules. Each
key must capture and replay in **both** ordinary and compact
profiles in fv2d, with equal complete visit digests after projection.
This explicitly includes the 96 original and 48 additional copy-owner
keys. Native F8 physical-v1 remains on its original quad path.

Amend the F9 proposal's classified counts and geometry prerequisite
paragraphs and the compact scope's corresponding F12 and polygon
overlap paragraphs, together in this scope. The historical independent
proposal and compact verdicts remain attached to their own exact
bytes; this amendment supplies updated obligations. Update both
`.github/scripts/f9_baseline_inventory.py` (provider expansion and
disposition) and `scripts/f9_executed_keys.py` (decoded shape).
The mixed geometry tokens are `indexed-copy-owner-mixed` and
`indexed-mixed`, with shape token `mixed-polygon` in both.

Independently derive census shape from actual vertex data. A checked
all-triangle conforming instance is triangular. A checked mesh with
different per-cell arities is mixed-polygon. A checked same-arity mesh
of at least five vertices or a checked quad mesh without a tensor
parallelogram chart is nonaffine-polygon. Rectangular or sheared-quad
classification uses the actual affine incidence and exact column and
row geometry, never the case name. Axis-aligned rectangles under a
quarter-turn or cyclic relabeling keep the rectangular tuple. A
non-axis-aligned affine parallelogram that projects to a tensor grid
keeps the sheared-quad tuple under the existing classifier. Attach a
distinct geometric variant receipt to those unchanged tuples. If
additional shapes are found at review, amend the independent census
before acceptance. The census includes mixed high-order physical and
copy-owner prerequisites, not only the new first-order positive
paths. On the current axes this yields 63,072 adapter keys and
41,472 F12 prerequisite keys before historical status groups.
The approved check/reconstruction restrictions still determine the
actual applicability of every selected tuple.

The two-dimensional rotation and cyclic ordering controls must execute
under both first-order profiles. F9-QUAD-CHART-NORMALIZATION records
cyclically numbered rectangles and sheared quads as open high-order
chart obligations, with future exact permutation, moment and same-
physics replay checks. Normalize only the checked chart view after
proving incidence and sample correspondence. Do not normalize
serialized native geometry in the historical path. F9-QUAD-AFFINE-ROTATION records the obliquely rotated structured
quad high-order route. Its current `invalid-boundary-cell` refusal
remains in this geometry amendment. It blocks cumulative F9 ACCEPT.
Its closure requires a checked general affine projection and
exact moment/sample equivalence, a nonconstant rotated dyadic
rectangle case exercising MUSCL and WENO, mapped transfer and
orientation word evidence, and a wrong-chart refusal. The current
provider `(s,y) -> (s+shear*y,y)` is insufficient; an obliquely
rotated tensor chart must not be reclassified as nonstructured. New nonstructured high-order triangle, arbitrary polygon
and mixed reconstruction providers remain F12 prerequisites.

## Shared contract and geometry checks

Use a single exact incidence/closure check under the preserved
four-edge wrapper, reusing the existing edge, orientation, midpoint,
reverse-edge, multiplicity, area and scatter-closure definitions.
For arbitrary cell cycles the indexed face witness gives the
dependent side index for each owner/neighbour or exterior occurrence.

For each interior face, find the owner edge with the given outward
area whose reverse is an edge of the neighbour. Require exactly one
candidate and exactly two global occurrences of that unoriented edge.
For each exterior face, find the owner edge with the given outward
area and exactly one global occurrence. When physical-v2 provides a
sample point, its equality to the actual edge midpoint is part of
candidate selection and can resolve edges with equal area vectors.
A copy-owner exterior record has no prescribed sample point, so its
unique selected edge provides the midpoint. An interior or exterior match with multiple candidates refuses with
ambiguous-polygon-incidence; neither a declared case name nor an unrelated geometric
edge may resolve it. Check duplicate records by their resolved exact
cell edge occurrences on the new geometry path. Two distinct edges
with the same vector are not duplicates. On the existing quad wrapper
retain the old owner/area and side-selection behavior and refusal
priority. In both paths every cell-edge occurrence appears exactly
once. Positive shoelace volume, simple counter-clockwise cell cycles,
conforming absolute endpoints, exact normal areas and exact incidence
closure are all checked. An edge crossing, nested overlapping
interiors or T junction lacking matched subfaces fails the new
geometry check. Exact global overlap, nesting and unmatched T-junction
checks are executable controls with native discriminants. The new
Lean theorem does not state a global mesh-topology result. Preserve
the existing quad witness and specialized historical checks.

In general polygon mode retain the stage 256-cell bound, 64 MiB input
bound and 64 MiB plus LF trace cap. Check
`2 * interiorFaceCount + exteriorFaceCount = sum(cellVertexCounts)`.
Read bounded raw JSON cell and vertex arrays and count the vertices
before numerical decoding of their coordinates. Cap 4096 total vertices
and 256 vertices per cell for the polygon path. These counts apply
before `CaseFile.Indexed.readRecords` and `decodeRecords` on that
path, as well as before costly polygon geometry evaluation. The
shape-based route may decode exactly four coordinates per cell to
choose between quad and polygon, after those bounded raw checks.
These limits apply to the new checked stage route and are resource
outcomes. They bound the pairwise cell simplicity work by 522,240
edge pairs and the global incidence candidate work by a bounded
4096-edge population. This is a conservative budget before results.
Parsing, the cardinality count, area scatter, hash-map occurrence
accumulation and coverage are linear in records apart from rational
arithmetic and equality cost. Naive matching and cell-level simplicity
take O(sum k²) for k vertices per cell. A global candidate crossing
or overlap pass has worst-case O(K²) for at most K=4096 vertices;
use exact bounding-box rejection before exact segment/containment
tests. Report actual cost and first refusal. An input at 64 MiB
with a well-formed 257-vertex cell refuses before pairwise work;
an input one byte over the existing maximum follows the historical
case-size guard. Record both. Keep 600 s and 4 GiB no swap for
short controls and the previously frozen limits of all other profiles.
Check the additional one-cell 256-vertex positive, a 16-cell total
4096-vertex positive and a 4097-vertex resource refusal with every
cell below or at the individual cap. In both admitted profiles
measure actual positive capture and replay wall and peak memory
under the short limit. The bounded positive geometry fixtures use
uniform compatible Euler data as cost controls.

Pass the checked geometry witness to the shared first-order sample
construction, flux, signed stage update and observer in both stage
formats. Use the actual edge occurrence for new polygon records.
The existing quad report fields, including axis and upper, remain
byte-for-byte as before for the same executed words, apart from the
required changed executable identity and corresponding envelope hash.
Compare the canonical bytes of each of the 96 amended ordinary
reports with its archived counterpart after substituting just the
new executable digest and recomputing the envelope hash. Compare
the realized visit payloads with the corresponding compact overlaps.
The polygon report emits `"owner":{"cell":0,"edge":2}` for cell 0,
local edge 2, using zero-based indices in the stored input cycle.
The key appears in the same interior and boundary face records
that currently carry owner metadata. Keep the existing interior
`neighbor` cell field. Resolve the matching reverse edge from the
same exact incidence witness during replay. Keep the original
axis and upper fields for existing quad and line site JSON.
Replay independently recomputes the original owner edge index from
the bound vertices and ordered records, and compares the ordinary
stage bytes. Compact capture hashes the full canonical stage visit,
including the polygon owner site, before projection. Compact replay
recomputes and compares that digest and expansion emits the same
verified ordinary field. Mutate the ordinary owner edge index and
rehash the envelope to obtain exit 2 `f9-stage-ledger-mismatch`.
Change an actual compact visit digest and rehash the compact envelope
to obtain exit 2 with the same existing `f9-stage-ledger-mismatch` outcome. Check both a
boundary and an interior polygon site and verify step expansion. Support checked geometry variants as additional witnesses,
not edits to the archived quadrilateral or F8 traces.

## Dispatch and refusal order

Leave the old indexed CLI, physical-v1 case path and spatial case
path exactly as they are. In the standard and compact F9 profiles,
with `copy-owner` or `euler-physical-v2` on an indexed mesh, read the raw reconstruction
spelling before choosing geometry, without validating the scheme
or changing the subsequent call to the existing scheme decoder.
Only the literal first-order spelling enters the new selection.
A missing or invalid spelling, or an explicit MUSCL or WENO
request, uses the current quad decoder and historical error
precedence. Continue to run the real scheme decoder after the
header so the legacy selector ordering still applies on those paths.

For eligible first order, read bounded indexed cell counts and raw
vertex-array sizes. Cells that are all 4-vertex and pass the existing
IsShearedCell shape predicates use the existing quad descriptor,
quad checks, exact site labels and quad report serialization.
Its original at-most-four-records-per-cell checks still apply.
Other cell arities or any failed sheared shape predicate select
the new polygon descriptor. In that path do not apply either
four-records-per-cell guard or `fitSize 4`. Check the 256-cell bound,
raw per-cell and total vertex limits, finite decoded records,
per-cell cardinality/area/cycle validity, and resolve unique
physical incidences. Preserve distinct resource outcomes.
This is selection by checked predicates, never a fallback after
a failed volume, orientation, partition or state check.
In particular spatial triangles stay on the old decoder and
retain `shape`. High-order cyclic, quarter-turn and obliquely rotated
quad cases stay on the old decoder and retain
`invalid-boundary-cell`. A triangle or mixed mesh at unapproved
high order retains `shape` when its counts pass the legacy
guard. A nonaffine quad within those counts retains
`invalid-boundary-cell`. The catalog's
`reject-unavailable-geometry-provider` is the control ID, not a
new runtime reason.

After the new geometry resource checks, an unequal count
`2·inside + boundary = Σ vertex counts` refuses as incomplete
before per-face matching. Once cardinalities match, evaluate
cell geometry, resolve owner/reverse/exterior candidates and
reject ambiguity, then check duplicate resolved occurrences,
partition, and exact closure. The independent global crossing, nesting
and overlap check runs after exact local closure and before constructing
an admitted header. This order guarantees that global refusal has
a successful local incidence witness. An extra duplicate record changes
the incidence count and gives the early incomplete refusal.
To test the resolved-duplicate guard, replace a different
record with a duplicate while leaving the count unchanged.
The quad wrapper separately keeps the prior order (cell
validity, owner/area duplicate, orientation, duplicate
occurrence, partition, closure). No polygon status or
precedence changes that quad wrapper.

The table describes negative and discriminating controls on the new
geometry path, before any stage, in ordinary and compact profiles
unless the row explicitly concerns the old guard. For the malformed
geometry controls use F9 first order and valid scheme and profile.
Require the requested profile kind whenever the case is decoded.

| Input | Reason and expected result |
| --- | --- |
| Changed shared face area with matched record counts | boundary-orientation-mismatch, refused exit 2 |
| Owner/neighbour swapped without area-sign reversal | boundary-orientation-mismatch, refused exit 2 |
| Clockwise cell | invalid-boundary-cell, refused exit 2 |
| Positive-area self-crossing cycle | invalid-boundary-cell, refused exit 2 |
| Repeated vertex/edge in a cell with matched counts | invalid-boundary-cell, refused exit 2 |
| Missing exterior record or open incidence cycle | incomplete-boundary-incidences, refused exit 2 |
| Zero-length edge in a cell, matched counts | invalid-boundary-cell, refused exit 2 |
| Missing reverse match on neighbour, matched counts | boundary-orientation-mismatch, refused exit 2 |
| Nonconforming T junction without split incidence, matched counts | boundary-orientation-mismatch, refused exit 2 |
| Incorrect decoded volume, matched counts | invalid-boundary-cell, refused exit 2 |
| When distinct exterior candidates have the same normal and no prescribed point resolves them | ambiguous-polygon-incidence, refused exit 2 |
| An extra duplicate boundary record | incomplete-boundary-incidences, refused exit 2 |
| A boundary record replaced by a duplicate, matched counts and unique chosen edge | duplicate-boundary-incidence, refused exit 2 |
| Misleading rectangle name on a nonconforming example | same boundary-orientation-mismatch, refused exit 2. Renaming a valid triangle must preserve its triangle selector and calculation |
| More than 256 vertices in one cell at the input bound or 4097 total below the input bound | polygon-geometry-scope, resource-exhausted exit 4 before pairwise work |
| Input one byte above the old case bound | report-limit, resource-exhausted exit 4 under the existing predecode reporting rule |

A crossing or overlap that survives local cycle checks and oriented
matching refuses as invalid-boundary-cell at the exact global check.
An admitted fixture at 256 per cell or 4096 total must capture and
replay within the short-control budget. The new polygon cap reason is
in the stage failure classifier for both profiles. The old
physical-mesh-scope subtype and exit code do not change.

Retire only the old ordinary and compact **first-order** triangle
shape and trapezoid invalid-boundary-cell refusals that this provider
replaces. Replace them with positive controls in the same change.
Keep higher-order, spatial and historical guards and their
reason/status tests unchanged. The new first-order header intentionally
changes some failures after polygon selection. A valid polygon
with a bad scheme now reaches the original scheme decoder. Pin
a bad `limiter` to exit 2 with
`$.scheme.limiter: limiter is only used with muscl reconstruction`
and a bad `correction` to exit 2 with `first-order-correction`.
Both baseline triangle requests refused as `shape`. A bounded
polygon with excess face records and a wrong incidence count now
refuses as `incomplete-boundary-incidences`. The control with five
duplicated exterior records exceeds the old four-exterior-per-cell
guard and previously refused as `physical-mesh-scope`. Preserve
all profile-appropriate status and no-output checks.

## Historical and native evidence

The old indexed command retains CaseFile.Indexed.decode2 and its
existing result shape. The immutable checksums in
benchmarks/fv2d/indexed-case-output-baseline.json remain unchanged.
For the same admissible initial words, use forward Euler and
legacy-endpoints in F9 to compare to the historical Rusanov(1/2).
The benchmark branch uses Fixed2D.eulerTransfer and the three CFL
forms use eulerPhysics with the same Rusanov dissipation convention.
Record actual dt, effective rate, state words, fluxes and resulting
balances. Exact mapped state words, fluxes and clocks on these
same-input parity controls are mandatory for F9-INDEXED-LEGACY-TOPOLOGY.
Any unexplained mismatch keeps that result open and blocks cumulative
F9 ACCEPT and merge. Different numeric paths with genuinely different
hypotheses need separate receipts and do not supply a parity result.

| F9 schedule | Historical authority for the matching Euler run |
| --- | --- |
| prescribed fixed dt, fixed count | indexedRun's .benchmark Euler branch in FV2Main.lean |
| CFL fixed with step count | indexedEulerRun with Schedule.fixedSteps |
| CFL fixed with final time | indexedEulerRun with Schedule.fixedTime |
| CFL adaptive with final time | indexedEulerRun with Schedule.adaptive |

Use the tagged nonconstant triangle on its recorded gamma and
legacy fixed step where the F9 guards admit it. Supply the separate
tagged variants at gamma 3/2 for all four F7 speed policies.
Include a nonconstant two-cell trapezoidal partition with interface
from (1/2,0) to (3/8,1) and volumes 7/16 and 9/16, a mixed
triangle/quad conforming fixture, the cyclically renumbered and
rotated quad variants, and both old quad geometries. Use the
existing selectable pressure/slip/reflected/symmetry and open/far-field
laws with genuine nonconstant values and prescribed midpoints
in all physically compatible first-order physical variants.
Independently verify and bind each actual branch.

Validate changed normal, owner/neighbour swapped without area sign
reversal, clockwise order, positive-area self-crossing cycle,
duplicated record/edge, wrong volume, missing boundary record and
incomplete cycle, zero edge, T-junction, unmatched neighbour edge,
and unequal transfer input with ambiguous coincident normals.
Give a nonconforming input a misleading rectangle name and check
the same geometry refusal. Also rename a valid triangle to rectangle
and check it is classified by its vertices and still executes.
For every control retain case, binary, payload, exit code, exact
capture/replay status, selector receipt and measured resource cost.

The 96 rectangular/sheared copy-owner first-order rows at the
current installed binary are the reference point. Run all 96
at the pinned current source and store the native verified result
for each row and its archive SHA-256. Use accurate first-order
fixture descriptions. Preserve ordinary quad, F8 and historical
read-only outputs for unchanged inputs. The earlier 96-row log
on fv2d 2cecc177 is useful history, not this prerequisite.
Collect exact compact-positive and ordinary-positive receipts for
the admitted keys, including current reproducible boundary calls.

## Lean contracts and result bindings

- F9-INDEXED-POLYGON-GEOMETRY. `polygon_geometry_sound` binds a
  successful rational cell check to positive exact volume,
  nondegenerate simple cycles, signed normal/endpoint matches,
  unique local-edge partition, valid exterior sample points
  and exact closure. The new witness is `CheckedPolygonGeometry`,
  which supplies the existing `PhysicalMesh.positiveVolumes` and
  `closedCells` fields from its proved decoded rational facts.
  For polygon meshes native and exact topology use the moved
  indexed topology, never the existing 1D line fallback.
  Preserve the 4-vertex `PhysicalMesh.vertices` and
  `exactVertices` fields and add a separate optional polygon witness
  and data. A protected quad proof reads its original 4-vertex fields.
  Pin and independently verify original quad source/type projections
  and compiled behavior, because the raw pretty types alone do not
  constrain the shape of the structure fields.
- F9-INDEXED-QUAD-PROJECTION. `check_geometry_quad_projection`
  relates the refactored quad checker to the archived quad check
  on the same quad inputs. It preserves equal successes and
  equal errors on the quad wrapper only. It does not equate any
  general polygon refusal with a quad error. Retain the accepted statements,
  `Challenges/F8.lean` and the raw-type pin. Prove the projection
  with independently checked positive and negative examples.
- F9-INDEXED-FIRST-TRACE. `first_order_face_trace_eq_mean` states
  that the checked side selection returns its cell's own mean.
  The old side labels and new edge occurrence labels therefore
  produce the same applied transfer on a quadrilateral.
  The positive control is one dyadic 2×2 rectangle with nonconstant
  pressure and density, in original and cyclically relabeled vertex
  order. The original uses the existing quad geometry and the cyclic
  case uses the polygon witness. Hold initial numerical data, volume,
  incidence order, speed, FE schedule and requested dt fixed.
  Compare initial and stage output words, actual dt, effective face
  rates and all oriented transfer words exactly, under both ordinary
  and compact profiles. Compare according to the existing order;
  document and prove the same mean sample under either site label.
- F9-INDEXED-LEGACY-TOPOLOGY. `indexed_topology_observations_eq`
  binds the moved indexed topology to the old node position,
  cell node order and face edge observations.
- F9-QUAD-CHART-NORMALIZATION remains open until exact side
  correspondence, width/moment witnesses, raw-type comparison
  and higher-order installed cases cover the compatible
  renumbered tensor inputs.
- F9-QUAD-AFFINE-ROTATION remains open until a general affine
  chart and its rotated higher-order controls have their checked
  bounds and installed receipts.

Store the existing checked quad witness when the header is built and
reuse it in first-order site construction. This removes the second
checkGeometry invocation and its reprStr refusal path. The exact
header refusal reasons remain the public reasons on the quad
route. New polygon centres use CaseFile.Indexed.Cell.center, the
arithmetic vertex mean; retain the old quad centre arithmetic and
report fields. The vertex mean is a sampling location, not a
claim of area-centroid or exact cell-average initialization.

Add bindings with their checked scope to the F9 results and
catalog, reusing CheckedGeometry and the common F8 result.
Freeze source pins separately where any protected body changes.
Do not add alternate solvers, unchecked geometric paths or
temporary axioms. Preserve initial entropy budgets, strict
blending, EPO, spatial cutoffs and all timed or refinement
criteria. Geometry availability alone does not close F9.

## Pinned baseline and resource fixture annex

The 96 corrected baseline cases were captured and independently
verified on source fv2d SHA-256
608f19fc34093d4010c32dbb02b056ebf48957d90495dcece64183a69ac2c46a.
All have native capture and replay exit zero, and separate case,
trace and executable bindings. Baseline JSON SHA-256
4c9d6f0a4f3a1cdb0ff629342129bbc12859c74bb0d6b3780e0dd539237f5118.
The cases, status receipts and raw reports are archived in
f09d-copy-owner-head-baseline.tar.zst, SHA-256
c145f411f951e941ce4f72f6a9baff18ef6fc203e37c0412deeaccd9027150a1.
The explicit cross-binary ordinary body parity log SHA-256 is
94b6e361c0b26ef0cc1e6024215ba222935341a3028d7dd064f09869d39b81fe.

Five preparatory cases reproduce the historical indexed acceptance
and current F9 ordinary/compact refusal on the nonaffine, mixed,
cyclic, quarter-turn and coincident-boundary-vector geometries.
Their exact geometry, source, status, and historical final output
identities are in f09d-polygon-scope-fixtures.log SHA-256
bda85de9ba6e50d2a620cea6d29c874f508405d262802b44cb6868128fe55f89.
They are controls on the pre-amendment binary.
On the amended binary, both profiles must admit and verify
`nonaffine`, `mixed`, `cyclic-quad` and `quarter-turn-quad`
under first order, with the classification and parity controls
above. The copy-owner L-shaped hexagon
`coincident-boundary-vectors` has independent edges with equal
outward vectors but no prescribed points to select them. Both
amended first-order profiles refuse it with
`ambiguous-polygon-incidence`, exit 2. That stronger geometry guard
is intended. The historical indexed command still succeeds.

The N1–N5 concrete case manifest is
f09d-polygon-v6-fixtures.json, SHA-256
b67c5475e4de539f5e14d2a825a89c2ade6b58015e629468cdffb625fde7aa40.
Each named case has both ordinary and compact versions. Two
separately closed triangles with a strictly nested interior and
two separately closed triangles with a proper crossing between
edges of different cells give independent global `invalid-boundary-cell`
refusals. They have exact local shoelace volumes, simple local
cycles, valid exterior incidences and zero scatter closure.
A physical-v2 triangle with a wrong dyadic boundary midpoint
has matching counts and areas but refuses exit 2 with
`boundary-orientation-mismatch`. The otherwise identical case
with the correct midpoint admits, replays and verifies the
far-field branch. The manifest also binds the two scheme controls,
the excess-incidence-count refusal and both exact quad projections.
Re-run the R3 F6, F7 and F8 regression rows on the amended installed
executables. Keep historical and new evidence scopes visible.


The resource fixtures use the 257 ordered points
`(i/256, (i/256)^2)` for integers i from 0 to 256, closed by
the segment from the last point to the first. The finite dyadic
coordinates and shoelace volume are fixed. Serialize the pinned
case template in each evidence kind, then append only ASCII spaces
to reach exactly 64 MiB or one more byte, with no trailing LF.
The four byte identities and both templates are registered by
f09d-polygon-budget-fixtures.json SHA-256
dc9fb14f78dba03c4cf9e36573ad1f6accd9c6783dfa0ae2f58cca59ac68d95a.
The exact-limit cases require exit 4 with polygon-geometry-scope,
before pairwise geometry. The one-over cases require the existing
input report-limit result before decoding geometry. These are
planned acceptance runs on the amended binary.

The three additional geometry size controls are in
f09d-polygon-budget-extra-fixtures.json SHA-256
23b7f1587029fb48f7c9412d668a2b38dbd5831ba27158e5453e776bbdd2d3f9.
Their template digests cover both profiles. They use CCW parabolic
cells placed at dyadic-separated x translations. Vertex counts
are [256], sixteen copies of 256, and fifteen copies of 256 followed
by 254 and 3. Record capture/replay and resource results after the
new path is implemented. No candidate polygon execution is yet
claimed by these generated inputs.

## Independent freeze

Opus 5.5 medium, read-only plan session
`2be62c67-eee8-47a5-9ee6-35fdeed6fa1e`, exit 0, froze the
scope at source `96dfaa07f15489e18f2fbab8b9a44a12f6ac9206`,
tree `f7a6d9de6f57096a8b366cb92d6194a8a2bda733`. Exact scope
SHA-256 `1286d68ceb82ec41447ca8ff598faaeaa5efed5613271c5a1c6677aa03888ca2`.
Private verdict SHA-256
`1f95deea6c7ebe19ab65cd2b78b2fdf48f4ccea1da284d3a6d93d0db329b9c86`.
Both open high-order affine variants block cumulative acceptance.
The old record guards bound each aggregate count by four times
the number of cells. Add a valid trapezoid with each incompatible
scheme option as well as the triangle tests. Retain the full
geometry, byte-parity and resource obligations in cumulative review.
