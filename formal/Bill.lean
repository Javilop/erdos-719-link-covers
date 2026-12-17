import Nondiscount
import Totals

/- Upper bounds on a link and on the link minus its projected rows. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

def bill (v : α) (F M : Family α) :=
  3*(full v F M).card + tau 2 (arrive v F M) + (discount v F M).card

theorem bill_count (v : α) (F M : Family α) :
    bill v F M + 2*(discount v F M).card = 3*(Link v M).card + tau 2 (arrive v F M) := by
  have s : discount v F M ⊆ Link v M := discount_sub
  have := card_le_card s
  unfold bill full
  rw [card_sdiff_of_subset s]
  omega

theorem discounted_price (m : MaximalSize F M) (sz : Uniform 4 F) (v : α) :
    tau 2 (Link v F \ discount v F M) ≤ 3*(full v F M).card + tau 2 (arrive v F M) := by
  classical
  obtain ⟨C,c,d,t⟩ := tau_witness (arrival_sz (r:=2) sz (M:=M) (v:=v))
  let D := (full v F M).biUnion faces
  have dsz : Uniform (2+1) (full v F M) := fun _ h =>
    at_link_size sz _ (link_sub m.1 (mem_sdiff.mp h).1)
  have cost : D.card ≤ 3*(full v F M).card := calc
    _ ≤ ∑ U ∈ full v F M, (faces U).card := card_biUnion_le
    _ ≤ ∑ _U ∈ full v F M, 3 :=
      sum_le_sum fun U u => card_image_le.trans (dsz U u).le
    _ = _ := by simp [Nat.mul_comm]
  refine tau_le ⟨D ∪ C,?_,?_,(card_union_le _ _).trans (Nat.add_le_add cost t)⟩
  · intro E e
    rcases mem_union.mp e with l|p
    · obtain ⟨U,u,incl⟩ := mem_biUnion.mp l
      exact face_card (dsz _ u) E incl
    exact c E p
  intro X x
  by_cases a : X ∈ arrive v F M
  · exact Pays.mono (d _ a) subset_union_right
  obtain ⟨U,u,k⟩ := nondiscount m sz (mem_sdiff.mp x).1 (mem_sdiff.mp x).2 a
  exact (face_buys (dsz U u) k).mono ((subset_biUnion_of_mem faces u).trans subset_union_left)

theorem bills (m : MaximalSize F M) (sz : Uniform 4 F) (v : α) :
    tau 2 (Link v F) ≤ bill v F M ∧
    tau 2 (Link v F \ Link v M) + (discount v F M).card ≤ bill v F M := by
  let L := Link v F \ discount v F M
  have sl : Uniform (2+1) L := fun _ x => at_link_size sz _ (mem_sdiff.mp x).1
  have sd : Uniform (2+1) (discount v F M) :=
    fun _ x => at_link_size sz _ (link_sub m.1 (discount_sub x))
  have sub : Link v F ⊆ L ∪ discount v F M := by
    intro X x
    by_cases h : X ∈ discount v F M
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨x,h⟩)
  have less : Link v F \ Link v M ⊆ L := by
    intro X x
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp x).1,fun h => (mem_sdiff.mp x).2 (discount_sub h)⟩
  have t := discounted_price m sz v
  exact ⟨(tau_join sl sd sub).trans (Nat.add_le_add t (tau_card sd)),
    Nat.add_le_add_right ((tau_mono less sl).trans t) _⟩

end Sauer.Links
