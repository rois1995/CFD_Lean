import CFDLean.Exec.FixedMeshFixtures
import Mathlib.Data.Rat.Defs

namespace ReviewCases.FixedMeshArray
open CFDLean.Exec.Mesh2D Fixtures

private def replay (x : Fixture ℚ) := do
  let m ← decode? (0 < ·) x.volumes x.faces x.boundaries
  let u ← field? x.means x.volumes.size
  let ext ← field? x.exterior x.boundaries.size
  let flux := upwind x.velocity
  let (f,b) := transfers m flux u ext
  let r := scatter m f b
  let next := step m (· * ·) flux (1/8) u ext
  let amount := (next.toArray.zipWith (· * ·) x.volumes).sum
  return (f.toArray,b.toArray,r.toArray,next.toArray,amount)

#guard replay triangles == some (#[6], #[-4,2,25,-2], #[4,17], #[3/2,63/16], 75/8)
#guard replay patch == some (#[2,4,-2,-4], #[0,1,6,3,0,0,8,0], #[1,3,6,8], #[7/8,21/8,5/4,3], 31/4)

private def swapped : Fixture ℚ :=
  { triangles with
    volumes := #[2,1]
    means := #[5,2]
    faces := #[(1,0,-1,2)]
    boundaries := triangles.boundaries.map fun (i,a) => (1-i,a)}

-- Independently permute cell labels, interior record order and boundary record order.
private def rotated : Fixture ℚ :=
  { patch with
    means := #[4,1,3,2]
    faces := #[(3,0,1,0),(1,3,0,1),(2,0,0,1),(1,2,1,0)]
    boundaries := patch.boundaries.reverse.map fun (i,a) => ((i+1)%4,a)}

#guard replay swapped == some (#[6], #[-4,2,25,-2], #[17,4], #[63/16,3/2], 75/8)
#guard replay rotated == some (#[4,-2,-4,2], #[0,8,0,0,3,6,1,0], #[8,1,3,6], #[3,7/8,21/8,5/4], 31/4)
#guard upwind ((2,-1) : Area ℚ) (1,2) 3 7 == 0
#guard replay {triangles with faces := #[], boundaries := #[], exterior := #[]} ==
  some (#[], #[], #[0,0], #[2,5], 12)
#guard (replay {triangles with faces := #[(2,0,-1,2)]}).isNone
#guard (replay {triangles with faces := #[(0,2,-1,2)]}).isNone
#guard (replay {triangles with faces := #[(1,1,-1,2)]}).isNone
#guard (replay {triangles with boundaries := #[(2,0,-2),(0,1,0),(1,1,2),(1,-2,0)]}).isNone
#guard (replay {triangles with volumes := #[0,2]}).isNone
#guard (replay {triangles with volumes := #[1,-2]}).isNone
#guard (replay {triangles with means := #[2]}).isNone
#guard (replay {triangles with exterior := #[]}).isNone

end ReviewCases.FixedMeshArray
