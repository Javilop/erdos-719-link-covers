import Grow

/- Transport a triple link and all of its maximum-packing deletions to twelve points. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

variable {β : Type*} [LinearOrder β] {f : α → β} {R : Family β}

theorem _root_.Sauer.Small.Good.nup_eq (g : Good f (pts H)) : nup (ren f H) = nup H := by
  apply le_antisymm (nup_bound.mp (on_renamed g (nup_bound.mpr le_rfl)))
  obtain ⟨M,m⟩ := pack_exists H
  have sm : Inside (pts H) M := fun _ p => inside_pts _ (m.1 p)
  rw [max_nup m, ←g.row_count sm]
  exact nup_ge (image_mono _ m.1) (g.pack sm m.2.1)

theorem _root_.Sauer.Small.Good.max_preimage (g : Good f (pts H)) (p : MaximalSize (ren f H) R) :
    MaximalSize H (orig f H R) := by
  obtain ⟨sub,pk,c⟩ := from_renamed g p.1 p.2.1
  refine ⟨sub,pk,?_⟩
  intro N n k
  rw [c,←max_nup p,g.nup_eq]
  exact nup_ge n k

theorem _root_.Sauer.Small.Good.residual (g : Good f (pts H)) (sz : Uniform 3 H) (R : Family β) :
    tau 2 (H \ orig f H R) ≤ tau 2 (ren f H \ R) := by
  have un : Uniform 3 (ren f H \ R) :=
    fun _ e => g.uniform inside_pts sz _ (mem_sdiff.mp e).1
  obtain ⟨C,u,h,l⟩ := tau_witness (r:=2) un
  have use : ∀ X ∈ H \ orig f H R, Pays C (X.image f) := by
    intro X x
    obtain ⟨hx,o⟩ := mem_sdiff.mp x
    exact h _ (mem_sdiff.mpr ⟨mem_image_of_mem (image f) hx,
      fun z => o (mem_filter.mpr ⟨hx,z⟩)⟩)
  obtain ⟨D,d,c,ds⟩ := pull_cover g u _ sdiff_subset use
  exact tau_le ⟨D,d,c,ds.trans l⟩

theorem _root_.Sauer.Small.Good.support (g : Good f (pts H)) : (pts (ren f H)).card = (pts H).card := by
  have eq : pts (ren f H) = (pts H).image f := by
    ext x
    constructor
    · intro t
      obtain ⟨U,u,p⟩ := point_iff.mp t
      obtain ⟨T,k,rfl⟩ := mem_image.mp u
      obtain ⟨v,z,rfl⟩ := mem_image.mp p
      exact mem_image_of_mem _ (point_iff.mpr ⟨T,k,z⟩)
    intro t
    obtain ⟨v,z,rfl⟩ := mem_image.mp t
    obtain ⟨U,u,p⟩ := point_iff.mp z
    exact point_iff.mpr ⟨_,mem_image_of_mem (image f) u,mem_image_of_mem _ p⟩
  rw [eq,g.size (Subset.refl (pts H))]

structure Expensive (H : Family α) : Prop where
  sz : Uniform 3 H
  ten : 10 ≤ nup H
  rem : ∀ P, MaximalSize H P → 2 * nup H < tau 2 (H \ P)

theorem Bad.expensive (h : Bad F) (low : UpToNine α) (p : v ∈ pts F) :
    Expensive (Link v F) := by
  refine ⟨at_link_size h.sz,(h.ten low p).1,?_⟩
  intro P m
  obtain ⟨a,b⟩ := h.without_rows p m
  omega

theorem Expensive.move (x : Expensive H) (g : Good f (pts H)) :
    Expensive (ren f H) := by
  refine ⟨g.uniform inside_pts x.sz,g.nup_eq.symm ▸ x.ten,?_⟩
  intro R p
  rw [g.nup_eq]
  exact (x.rem _ (g.max_preimage p)).trans_le (g.residual x.sz R)

theorem Expensive.high (x : Expensive H) : 2 * nup H < tau 2 H := by
  obtain ⟨P,p⟩ := pack_exists H
  exact (x.rem _ p).trans_le (tau_mono sdiff_subset x.sz)


end Sauer.Links
