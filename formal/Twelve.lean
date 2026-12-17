import Tile

/- Block system of Section 10. Only the listed natural numbers and the kernel are used. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links

def tilesTwelve : List (Tile 12) :=
  [⟨0, 1, 4, 5⟩,
   ⟨0, 1, 6, 7⟩,
   ⟨0, 1, 8, 10⟩,
   ⟨0, 1, 9, 11⟩,
   ⟨0, 2, 3, 5⟩,
   ⟨0, 2, 6, 8⟩,
   ⟨0, 2, 7, 11⟩,
   ⟨0, 2, 9, 10⟩,
   ⟨0, 3, 10, 11⟩,
   ⟨0, 3, 6, 9⟩,
   ⟨0, 3, 7, 8⟩,
   ⟨0, 4, 6, 10⟩,
   ⟨0, 4, 7, 9⟩,
   ⟨0, 4, 8, 11⟩,
   ⟨0, 5, 6, 11⟩,
   ⟨0, 5, 7, 10⟩,
   ⟨0, 5, 8, 9⟩,
   ⟨1, 2, 10, 11⟩,
   ⟨1, 2, 3, 4⟩,
   ⟨1, 2, 6, 9⟩,
   ⟨1, 2, 7, 8⟩,
   ⟨1, 3, 6, 10⟩,
   ⟨1, 3, 7, 9⟩,
   ⟨1, 3, 8, 11⟩,
   ⟨1, 4, 6, 11⟩,
   ⟨1, 4, 7, 10⟩,
   ⟨1, 4, 8, 9⟩,
   ⟨1, 5, 6, 8⟩,
   ⟨1, 5, 7, 11⟩,
   ⟨1, 5, 9, 10⟩,
   ⟨2, 3, 6, 11⟩,
   ⟨2, 3, 7, 10⟩,
   ⟨2, 3, 8, 9⟩,
   ⟨2, 4, 6, 7⟩,
   ⟨2, 4, 8, 10⟩,
   ⟨2, 4, 9, 11⟩,
   ⟨2, 5, 6, 10⟩,
   ⟨2, 5, 7, 9⟩,
   ⟨2, 5, 8, 11⟩,
   ⟨3, 4, 6, 8⟩,
   ⟨3, 4, 7, 11⟩,
   ⟨3, 4, 9, 10⟩,
   ⟨3, 5, 6, 7⟩,
   ⟨3, 5, 8, 10⟩,
   ⟨3, 5, 9, 11⟩,
   ⟨4, 5, 10, 11⟩,
   ⟨4, 5, 6, 9⟩,
   ⟨4, 5, 7, 8⟩,
   ⟨6, 7, 10, 11⟩,
   ⟨6, 8, 9, 11⟩,
   ⟨7, 8, 9, 10⟩]

def blocksTwelve := Tile.family tilesTwelve

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem blocksTwelve_spec :
    blocksTwelve.card = 51 ∧ Uniform 4 blocksTwelve ∧ Packed blocksTwelve := by
  have v : Tile.valid tilesTwelve = true := by decide +kernel
  exact Tile.sound tilesTwelve v


end Sauer.Links
