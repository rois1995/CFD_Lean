import CFDLean.Exec.FixedMesh

namespace CFDLean.Exec.Mesh2D.Fixtures

/-- Raw fixtures go through the same geometry checks as any other indexed input. -/
structure Fixture (α : Type) where
  volumes : Array α
  faces : Array (Nat × Nat × Area α)
  boundaries : Array (Nat × Area α)
  velocity : Area α
  means : Array α
  exterior : Array α

variable {α : Type} [OfNat α 0] [OfNat α 1] [OfNat α 2] [OfNat α 3] [OfNat α 4] [OfNat α 5] [Neg α]

def triangles : Fixture α :=
  ⟨#[1,2], #[(0,1,-1,2)], #[(0,0,-2),(0,1,0),(1,1,2),(1,-2,0)],
   (1,2), #[2,5], #[1,1,1,1]⟩

def patch : Fixture α :=
  ⟨#[1,1,1,1], #[(0,1,1,0),(2,3,1,0),(0,2,0,1),(1,3,0,1)],
   #[(0,-1,0),(0,0,-1),(1,1,0),(1,0,-1),(2,-1,0),(2,0,1),(3,1,0),(3,0,1)],
   (2,-1), #[1,3,2,4], #[0,0,0,0,0,0,0,0]⟩

end CFDLean.Exec.Mesh2D.Fixtures
