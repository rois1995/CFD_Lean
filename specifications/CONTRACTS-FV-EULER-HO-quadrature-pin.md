# F9A quadrature fold source transition

The F9 scientific proposal is frozen at `f271122ae9506fe69ee49ac2a81943f84a1570d7`.
The only live source affected is `CFDLean/Exec/FV/CartesianWeno.lean` from the exact predecessor
`27116a1733562b2084a408cce45a64c096ef121b`.

| Object | SHA-256 |
| --- | --- |
| Source predecessor | `dff641a929436f82d1246e3e0c689978ef49d8271b8bfb033b97062fdcf8c947` |
| Exact preview | `9b7f7b664a26d4cc43eff6ba1a67d3a6a2d91b395c3792e232997018da7057da` |
| Source successor | `bf4133e73df3c1cc3ce9127578386cd094ec629deee6c0a1462bd27e906c6cfc` |

Extract the ordered native Cartesian weighted fold without changing the
initial value, node order, point weights, actual area, or arithmetic. The
new typed inputs supply the transfer at one node and that node's weight.
The old Cartesian path passes the same two-state transfer and weights.
The physical path passes its realized transfers, which can include
direct boundary laws. It must not synthesize a second state for a direct
transfer. Existing point rules keep their established direct result.

Verify equality by reduction for the previous generic body and at real
and Float types, bind the archived body to the exact predecessor bytes,
and repeat the historical comparator, replay, and existing quadrature
refinement proofs. This fixes a native source transition only. The F9
claims for selected node states, rate and admissibility, entropy and error
remain under the cumulative review. No changes to the old pin values,
imports of the file, or other historical source or statement bindings.
Validate this exact successor and ancestry before projecting to the
prior exact transverse successor, then run the earlier accepted chain.
