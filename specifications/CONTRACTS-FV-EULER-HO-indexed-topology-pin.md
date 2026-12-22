# F9 historical indexed topology source pin

The independently frozen F9 first-order polygon geometry scope
requires a shared indexed topology provider and the result
F9-INDEXED-LEGACY-TOPOLOGY. This supplementary source amendment
moves only the pre-existing topology constructor into a shared
module so it can also serve the checked polygon stage path.
No solver operation, input decoder, dispatch order, approved
statement, node order, record order or historical output changes.

The only changed protected module is FV2Main.lean. At the clean
scope HEAD 9bdd74677eaeee3466caf8b94257cdc39fe68b80 and tree
3c27a034bbd116b1cc0b1145a9dff4af1193360a its reviewed predecessor
blob is 354956b12dbb8984cbaaf9ad0bd8589e5dfcff56 with SHA-256
e4442f42c3f2f562d7a79eb0f82826d074cb6be10c374cfa290734901cd1c7d7.
The exact proposed successor blob is
09cc351227364e2ec85da0ce104e447b0ad763fe with SHA-256
c5a4659252cee25b7ac25398ec3efaa59d3e0f952277d7eb08ed4ddb66b1de39.
It replaces the one import of CaseFile.Indexed with
CaseFile.IndexedTopology and changes the body of the same private
indexedTopology declaration to r.topology. It changes no other bytes.

The new CaseFile/IndexedTopology.lean blob is
2531e9f06c47834f056c658c89fca4e9c1d00e74 with SHA-256
024f59947103fde2d865bb13b084fa371c596cb5f1a03e016cca56750270bfae.
It imports the old CaseFile.Indexed definitions without altering
that protected file. The generic provider uses the same Node,
Edge, nodePosition, cellNodes and faceEdges as the predecessor.
The new theorem indexed_topology_observations_eq checks those
observations definitionally. It does not assert numerical parity
for paths using different operations or initial values.

Before the old spatial projection, extend the official verifier
with one source projection for this exact transition. Check both
fixed blobs and SHA-256 values, source/scope ancestry, the precise
import replacement and function-body replacement, and the added
module's bytes and imports. Return the exact predecessor to the
older spatial and driver projections. Do not edit those projections
or pins. Add negative controls changing either successor body,
the new module, import, ancestry or scope hash. On the exact
amended binary rerun the released indexed fixture checksums and
independent stage parity controls, including all four schedule
forms named in the frozen polygon scope and the F6–F8 regressions.
