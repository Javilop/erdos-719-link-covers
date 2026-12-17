import WeakLinks

/- Renaming a packing. Maps need only be injective on the points currently
   in use. -/
set_option autoImplicit false
open Finset
namespace Sauer.Small
variable {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    {S U V : Finset α} {M : Family α} {B : Finset β}

def ren (f : α → β) (M : Family α) := M.image (image f)
def Inside (S : Finset α) (M : Family α) : Prop := ∀ U ∈ M, U ⊆ S
def Good (f : α → β) (S : Finset α) : Prop := Set.InjOn f ↑S

omit [DecidableEq α] [DecidableEq β] in
theorem Good.sub (a : Good f S) (u : U ⊆ S) : Good f U :=
  fun _ x _ y => a (u x) (u y)

omit [DecidableEq α] in
theorem Good.size (a : Good f S) (u : U ⊆ S) : (U.image f).card = U.card :=
  card_image_of_injOn (a.sub u)

omit [DecidableEq α] in
theorem Good.lift_subset (a : Good f S) (u : U ⊆ S) (v : V ⊆ S)
    (le : U.image f ⊆ V.image f) : U ⊆ V := by
  intro x hx
  obtain ⟨y,hy,e⟩ := mem_image.mp (le (mem_image_of_mem f hx))
  exact a (v hy) (u hx) e ▸ hy

omit [DecidableEq α] in
theorem Good.row_eq (a : Good f S) (u : U ⊆ S) (v : V ⊆ S)
    (e : U.image f = V.image f) : U = V :=
  Subset.antisymm (a.lift_subset u v e.subset) (a.lift_subset v u e.symm.subset)

omit [DecidableEq α] in
theorem Good.family (a : Good f S) (ins : Inside S M) :
    Set.InjOn (image f) ↑M :=
  fun _ u _ v => a.row_eq (ins _ u) (ins _ v)

omit [DecidableEq α] in
theorem Good.row_count (a : Good f S) (ins : Inside S M) :
    (ren f M).card = M.card := card_image_of_injOn (a.family ins)

theorem Good.inter (a : Good f S) (u : U ⊆ S) (v : V ⊆ S) :
    ((U.image f) ∩ (V.image f)).card = (U ∩ V).card := by
  have t : Set.InjOn f ((↑U : Set α) ∪ ↑V) := by
    apply Set.InjOn.mono _ (show Set.InjOn f ↑S from a)
    exact fun _ x => x.elim (fun h => u h) (fun h => v h)
  rw [← image_inter_of_injOn U V t,a.size (inter_subset_left.trans u)]

theorem Good.diff (a : Good f S) (u : U ⊆ S) (v : V ⊆ S) :
    (U.image f \ V.image f).card = (U \ V).card := by
  have e := card_sdiff_add_card_inter (U.image f) (V.image f)
  rw [a.inter u v,a.size u] at e
  have := card_sdiff_add_card_inter U V
  omega

theorem Good.contacts (a : Good f S) (u : U ⊆ S) (v : V ⊆ S) :
    Touch (U.image f) (V.image f) ↔ Touch U V := by
  rw [Touch,Touch,a.diff u v,a.diff v u]

theorem Good.pack (a : Good f S) (ins : Inside S M) (pk : Packed M) :
    Packed (ren f M) := by
  intro X x Y y t
  obtain ⟨U,u,rfl⟩ := mem_image.mp x
  obtain ⟨V,v,rfl⟩ := mem_image.mp y
  rw [pk U u V v ((a.contacts (ins U u) (ins V v)).mp t)]

omit [DecidableEq α] in
theorem Good.uniform (a : Good f S) (ins : Inside S M) {k : ℕ} (sz : Uniform k M) :
    Uniform k (ren f M) := by
  intro X x
  obtain ⟨U,u,rfl⟩ := mem_image.mp x
  rw [a.size (ins _ u),sz _ u]

def takeBack (f : α → β) (U : Finset α) (B : Finset β) := U.filter fun x => f x ∈ B

omit [DecidableEq α] in
theorem take_image (sub : B ⊆ U.image f) : (takeBack f U B).image f = B := by
  ext y
  constructor
  · intro j
    obtain ⟨x,hx,rfl⟩ := mem_image.mp j
    exact (mem_filter.mp hx).2
  · intro z
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub z)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,z⟩,rfl⟩

end Sauer.Small
