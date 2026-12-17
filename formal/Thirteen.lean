import Tile

/- Block system of Section 10. Only the listed natural numbers and the kernel are used. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links

def tilesThirteen : List (Tile 13) :=
  [⟨0, 1, 11, 12⟩,
   ⟨0, 1, 2, 6⟩,
   ⟨0, 1, 3, 4⟩,
   ⟨0, 1, 5, 10⟩,
   ⟨0, 1, 7, 8⟩,
   ⟨0, 2, 4, 10⟩,
   ⟨0, 2, 5, 7⟩,
   ⟨0, 2, 8, 12⟩,
   ⟨0, 2, 9, 11⟩,
   ⟨0, 3, 5, 12⟩,
   ⟨0, 3, 6, 9⟩,
   ⟨0, 3, 7, 10⟩,
   ⟨0, 3, 8, 11⟩,
   ⟨0, 4, 5, 9⟩,
   ⟨0, 4, 6, 8⟩,
   ⟨0, 4, 7, 11⟩,
   ⟨0, 5, 6, 11⟩,
   ⟨0, 6, 10, 12⟩,
   ⟨0, 7, 9, 12⟩,
   ⟨0, 8, 9, 10⟩,
   ⟨1, 2, 3, 11⟩,
   ⟨1, 2, 4, 5⟩,
   ⟨1, 2, 7, 10⟩,
   ⟨1, 2, 8, 9⟩,
   ⟨1, 3, 10, 12⟩,
   ⟨1, 3, 5, 9⟩,
   ⟨1, 3, 6, 8⟩,
   ⟨1, 4, 7, 12⟩,
   ⟨1, 4, 8, 11⟩,
   ⟨1, 4, 9, 10⟩,
   ⟨1, 5, 6, 7⟩,
   ⟨1, 5, 8, 12⟩,
   ⟨1, 6, 10, 11⟩,
   ⟨1, 6, 9, 12⟩,
   ⟨1, 7, 9, 11⟩,
   ⟨2, 10, 11, 12⟩,
   ⟨2, 3, 4, 8⟩,
   ⟨2, 3, 5, 6⟩,
   ⟨2, 3, 7, 12⟩,
   ⟨2, 3, 9, 10⟩,
   ⟨2, 4, 6, 12⟩,
   ⟨2, 4, 7, 9⟩,
   ⟨2, 5, 8, 11⟩,
   ⟨2, 5, 9, 12⟩,
   ⟨2, 6, 7, 11⟩,
   ⟨2, 6, 8, 10⟩,
   ⟨3, 4, 10, 11⟩,
   ⟨3, 4, 6, 7⟩,
   ⟨3, 4, 9, 12⟩,
   ⟨3, 5, 7, 11⟩,
   ⟨3, 5, 8, 10⟩,
   ⟨3, 6, 11, 12⟩,
   ⟨3, 7, 8, 9⟩,
   ⟨4, 5, 11, 12⟩,
   ⟨4, 5, 6, 10⟩,
   ⟨4, 5, 7, 8⟩,
   ⟨4, 6, 9, 11⟩,
   ⟨4, 8, 10, 12⟩,
   ⟨5, 6, 8, 9⟩,
   ⟨5, 7, 10, 12⟩,
   ⟨5, 9, 10, 11⟩,
   ⟨6, 7, 8, 12⟩,
   ⟨6, 7, 9, 10⟩,
   ⟨7, 8, 10, 11⟩,
   ⟨8, 9, 11, 12⟩]

def blocksThirteen := Tile.family tilesThirteen

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem blocksThirteen_spec :
    blocksThirteen.card = 65 ∧ Uniform 4 blocksThirteen ∧ Packed blocksThirteen := by
  have v : Tile.valid tilesThirteen = true := by decide +kernel
  exact Tile.sound tilesThirteen v


end Sauer.Links
