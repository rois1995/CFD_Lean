# First-order 2D Euler on the fixed-mesh face loop

**Proposed for independent freeze.** This contract covers one common Forward Euler step for the ideal gas on
fixed positive-volume cells. Interior traces are the owner and neighbor means. Each boundary record has one
prescribed exterior mean, which may be realized by copying its owner's old state. Geometry carries the integrated
outward area vector. A separate field carries density, the two momentum densities and total energy density.

| ID | Proposed exact-real claim |
|---|---|
| E2-F | For admissible ideal-gas means and γ > 1, use the accepted two-dimensional physical flux Φ(U,A) directly. The Rusanov transfer is (Φ(L,A)+Φ(R,A)−α(R−L))/2. The endpoint speed is abs(m·A/ρ)+sqrt(γp/ρ) sqrt(A·A), and α is the maximum of the two endpoint speeds. Equal states give Φ. Swapping states and reversing A negates the transfer, including at zero area. |
| E2-K | On a cell with zero oriented-area closure defect, a uniform state remains unchanged for arbitrary dt when each realized exterior transfer agrees with the constant physical flux. Use linearity of Φ in A and MD-K. |
| E2-C | Each component of the volume-weighted total changes by minus dt times its realized total boundary flux. Empty boundary gives exact conservation. Use MD-U with the same single oriented transfer per face. |
| E2-U | Over real arithmetic, the four-component array update equals the mathematical Euler step at every cell. Reuse the scalar milestone's checked mesh, transfers, signed scatter and local update. Native fixtures exercise the same traversal. |

## Independent triangle oracle

Use the scalar triangle fixture with volumes (1,2), owner-oriented shared area (−1,2), γ=2 and dt=1/8.
Set L=(2,2,−2,7) and R=(4,4,−4,14). Their pressures are 5 and 10. Both velocities are (1,−1), so the
shared mass transport velocity is −3 and the area-scaled maximum speed is 3+sqrt(5)sqrt(5)=8.
Prescribe the old owner state on each exterior face.

| Quantity | Density, x momentum, y momentum, total energy |
|---|---|
| Interior transfer | (−17, −49/2, 32, −82) |
| Owner residual | (−11, −27/2, 16, −46) |
| Neighbor residual | (5, 5/2, 0, 10) |
| Boundary rate | (−6, −11, 16, −36) |
| Updated owner | (27/8, 59/16, −4, 51/4) |
| Updated neighbor | (59/16, 123/32, −4, 107/8) |
| Total before and after | (10,10,−10,35) and (43/4,91/8,−12,79/2) |

Repeat the face calculation with swapped states and reversed area. Check uniform compatible boundary data on
the four-cell patch. Run the scalar reference cases through the same native executable. Exact-real statements
do not certify floating-point rounding, preservation of positivity after the update, CFL stability, time
accuracy or higher-order reconstruction. Mesh import and moving meshes remain separate.

Stack parent `adb6f9220c6fece7f0ebd2154a8a9aaad29b08ab` supplies FGA's representation and traversal.
The proposal revision is independently reviewable before the provisional implementation. Freeze and implementation
acceptance are separate decisions, both pending.
