# C3 · Isolate the shared uniform Burgers schedule

The live uniform Burgers FE definition and autonomous SSP tableaus load without the historical array kernel or its comparison modules. Forward Euler, SSPRK2 and SSPRK3 use the same spatial operator, mesh and periodic flux. The dyadic method uses that same pure schedule and retains the indexed implementation selected by its existing compiler equality. The historical dispatch and its accepted equalities remain in their current module until the replay and catalogue archive is connected.

## Principles compliance

Apply principles 2, 7 through 12 and 18 of the [repository principles](../roadmap/PRINCIPLES.md). The uniform real schedule has exact refinement and size theorems for all three integrators. With the accepted CFL, every iteration preserves the initial component bounds and does not increase total variation. With nonzero width, every iteration preserves the sum. The refinement and iterated claims use the existing mathematical Rusanov steps and generic transfer proofs. Check their transitive Lean dependencies against the historical array functions. Check the physical imports of the live pure implementation and run the archived Euler replay on the same candidate to verify its independent executable closure.

The active claims are candidates. Before removing the old functions, bind the original word, replay, and theorem records under a separate retirement amendment.
