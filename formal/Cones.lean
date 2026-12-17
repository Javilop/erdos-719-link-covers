import OrderedLinks
import Decomposition

/- Passing from an ordered link back to its parent family.
   Compare the link argument of C. Davis and contributors in the article. -/
set_option autoImplicit false
open Finset
namespace Sauer.Small
variable {α : Type*} [LinearOrder α] {F G M C N D : Family α} {r b : ℕ} {v : α}

noncomputable def Residue (v : α) (F M : Family α) : Family α := by
  classical
  exact F.filter fun U => v ∉ U ∧ ¬Pays M U

theorem at_residue {U : Finset α} :
    U ∈ Residue v F M ↔ U ∈ F ∧ v ∉ U ∧ ¬Pays M U := by
  classical
  exact mem_filter

theorem cone_size (sub : M ⊆ Link v F) : (M.image (insert v)).card = M.card := by
  apply card_image_of_injOn
  intro U u V w eq
  have hc := congrArg (fun A : Finset α => A.erase v) eq
  simpa only [erase_insert (at_link.mp (sub u)).1,erase_insert (at_link.mp (sub w)).1] using hc

theorem cone_pack (sub : M ⊆ Link v F) (pm : Packed M) :
    Packed (M.image (insert v)) := by
  intro X hx Y hy t
  obtain ⟨U,u,rfl⟩ := mem_image.mp hx
  obtain ⟨V,w,rfl⟩ := mem_image.mp hy
  apply congrArg (insert v)
  apply pm _ u _ w
  constructor
  · refine le_trans (card_le_card ?_) t.1
    intro x h
    obtain ⟨xu,xV⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_insert_of_mem xu,fun ix =>
      (mem_insert.mp ix).elim (fun e => (at_link.mp (sub u)).1 (e ▸ xu)) xV⟩
  · refine le_trans (card_le_card ?_) t.2
    intro x h
    obtain ⟨xw,xU⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_insert_of_mem xw,fun ix =>
      (mem_insert.mp ix).elim (fun e => (at_link.mp (sub w)).1 (e ▸ xw)) xU⟩

theorem cone_apart (sub : M ⊆ Link v F) (rest : N ⊆ Residue v F M) :
    Apart (M.image (insert v)) N := by
  intro X x Y y t
  obtain ⟨U,u,rfl⟩ := mem_image.mp x
  obtain ⟨_,out,miss⟩ := at_residue.mp (rest y)
  have clear := t.side (mem_insert_self v U) out
  rw [erase_insert (at_link.mp (sub u)).1] at clear
  exact miss ⟨U,u,clear⟩

theorem cone_cover (sz : Uniform (r+2) F) (sub : M ⊆ Link v F)
    (link : Desired (Link v F) M r) (res : Desired (Residue v F M) N (r+1)) :
    ∃ B : Family α, Uniform (r+1) B ∧ Covers F B ∧
        B.card ≤ (r+1) * ((M.image (insert v)).card+N.card) := by
  classical
  obtain ⟨C,c,cc,sc⟩ := link
  obtain ⟨D,d,dd,sd⟩ := res
  let L := C.filter fun X => v ∉ X
  let E := L.image (insert v)
  refine ⟨(E ∪ M) ∪ D,?_,?_,?_⟩
  · intro X x
    rcases mem_union.mp x with e | e
    · rcases mem_union.mp e with m | m
      · obtain ⟨Y,y,rfl⟩ := mem_image.mp m
        obtain ⟨cy,vy⟩ := mem_filter.mp y
        rw [card_insert_of_notMem vy,c Y cy]
      · exact at_link_size sz _ (sub m)
    · exact d _ e
  · intro U u
    by_cases vu : v ∈ U
    · have h : U.erase v ∈ Link v F := at_link.mpr ⟨notMem_erase _ _,by rwa [insert_erase vu]⟩
      obtain ⟨Y,y,small⟩ := cc _ h
      have hy : Y ∈ L := mem_filter.mpr ⟨y,fun vy => notMem_erase _ _ (small vy)⟩
      exact ⟨insert v Y,mem_union_left _ (mem_union_left _ (mem_image_of_mem (insert v) hy)),
        insert_subset vu (small.trans (erase_subset _ _))⟩
    by_cases pm : Pays M U
    · exact Pays.mono pm (subset_union_right.trans subset_union_left)
    · exact Pays.mono (dd U (at_residue.mpr ⟨u,vu,pm⟩)) subset_union_right
  · rw [cone_size sub]
    have se : E.card ≤ r*M.card :=
      (card_image_le.trans (card_filter_le _ _)).trans sc
    calc
      _ ≤ (E ∪ M).card + D.card := card_union_le _ _
      _ ≤ E.card + M.card + D.card := Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ r*M.card + M.card + (r+1)*N.card := Nat.add_le_add (Nat.add_le_add_right se _) sd
      _ = _ := by ring

end Sauer.Small
