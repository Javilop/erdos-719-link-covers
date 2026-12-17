import OrderedTransfer

/- Section 2. A packing and a cover of the rest of the link are enough.
   Adapted from the ordered-link transfer in the author's earlier paper.
   Compare Davis and contributors, Two reductions for the exact Erdős--Sauer problem. -/
set_option autoImplicit false
open Finset Sauer.Small
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ}

def pts (F : Family α) := F.biUnion id

theorem point_iff : v ∈ pts F ↔ ∃ U ∈ F, v ∈ U := by
  simp only [pts, mem_biUnion, id_eq]

theorem pts_mono (sub : H ⊆ F) : pts H ⊆ pts F := by
  intro x hx
  obtain ⟨U,u,p⟩ := point_iff.mp hx
  exact point_iff.mpr ⟨U,sub u,p⟩

theorem link_strict (p : v ∈ pts F) : pts (Link v F) ⊂ pts F := by
  constructor
  · intro x hx
    obtain ⟨U,u,z⟩ := point_iff.mp hx
    exact point_iff.mpr ⟨insert v U,(at_link.mp u).2,mem_insert_of_mem z⟩
  · intro h
    obtain ⟨U,u,z⟩ := point_iff.mp (h p)
    exact (at_link.mp u).1 z

theorem proper_residue (p : v ∈ pts F) (M : Family α) : Residue v F M ⊂ F := by
  refine ⟨fun _ h => (at_residue.mp h).1,?_⟩
  intro sub
  obtain ⟨U,u,q⟩ := point_iff.mp p
  exact (at_residue.mp (sub u)).2.1 q

theorem combine_cost (sz : Uniform (r+2) F) (sub : M ⊆ Link v F)
    (u : Uniform r C) (hit : Covers (Link v F \ M) C)
    (d : Uniform (r+1) D) (cover : Covers (Residue v F M) D) :
    ∃ B, Uniform (r+1) B ∧ Covers F B ∧ B.card ≤ C.card + M.card + D.card := by
  let L := C.filter fun X => v ∉ X
  let E := L.image (insert v)
  refine ⟨(E ∪ M) ∪ D,?_,?_,?_⟩
  · intro X x
    rcases mem_union.mp x with e | e
    · rcases mem_union.mp e with m | m
      · obtain ⟨Y,y,rfl⟩ := mem_image.mp m
        obtain ⟨cy,vy⟩ := mem_filter.mp y
        rw [card_insert_of_notMem vy,u Y cy]
      · exact at_link_size sz _ (sub m)
    · exact d _ e
  · intro U uU
    by_cases pm : Pays M U
    · exact Pays.mono pm (subset_union_right.trans subset_union_left)
    by_cases vu : v ∈ U
    · have h : U.erase v ∈ Link v F := at_link.mpr ⟨notMem_erase _ _, by rwa [insert_erase vu]⟩
      have out : U.erase v ∉ M := fun z => pm ⟨_,z,erase_subset _ _⟩
      obtain ⟨Y,y,small⟩ := hit _ (mem_sdiff.mpr ⟨h,out⟩)
      have hy : Y ∈ L := mem_filter.mpr ⟨y,fun vy => notMem_erase _ _ (small vy)⟩
      exact ⟨insert v Y,mem_union_left _ (mem_union_left _ (mem_image_of_mem (insert v) hy)),
        insert_subset vu (small.trans (erase_subset _ _))⟩
    exact Pays.mono (cover U (at_residue.mpr ⟨uU,vu,pm⟩)) subset_union_right
  · have se : E.card ≤ C.card := card_image_le.trans (card_filter_le _ _)
    exact (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right se _)) _)

def Allowance (r : ℕ) (H : Family α) : Prop :=
  ∃ M ⊆ H, Packed M ∧ Desired (H \ M) M r

theorem one_step (sz : Uniform (r+2) F) (a : Allowance r (Link v F))
    (res : ∀ M, M ⊆ Link v F → Packed M → Paid (r+1) (Residue v F M)) :
    Paid (r+1) F := by
  obtain ⟨M,sub,pm,C,uc,hit,sc⟩ := a
  obtain ⟨N,rest,pn,D,ud,cov,sd⟩ := res _ sub pm
  have within : N ⊆ F := fun _ h => (at_residue.mp (rest h)).1
  apply pack_glue (image_subset_iff.mpr fun X x => (at_link.mp (sub x)).2)
    within (cone_apart sub rest) (cone_pack sub pm) pn
  obtain ⟨B,h,c,l⟩ := combine_cost sz sub uc hit ud cov
  refine ⟨B,h,c,l.trans ?_⟩
  rw [cone_size sub]
  calc
    _ ≤ r*M.card+M.card + (r+1)*N.card := Nat.add_le_add (Nat.add_le_add_right sc _) sd
    _ = _ := by ring

def WeakTriples (α : Type*) [LinearOrder α] (b : ℕ) :=
  ∀ H : Family α, Uniform 3 H → (pts H).card ≤ b → Allowance 2 H

theorem on_points (law : WeakTriples α b) (sz : Uniform 4 F)
    (cap : (pts F).card ≤ b+1) : Paid 3 F := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with h|⟨U,u⟩
    · subst F; exact paid_empty
    obtain ⟨v,z⟩ := card_pos.mp (show 0 < U.card by rw [sz _ u];decide)
    have p : v ∈ pts F := point_iff.mpr ⟨_,u,z⟩
    have lt := card_lt_card (link_strict p)
    apply one_step sz (law (Link v F) (at_link_size sz) (by omega))
    intro M _ _
    have less := proper_residue p M
    exact ih _ less (fun V j => sz _ (less.1 j)) ((card_le_card (pts_mono less.1)).trans cap)

end Sauer.Links
