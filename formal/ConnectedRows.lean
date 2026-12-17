import Minimal

/- A maximum packing in a minimum triple obstruction uses at most two new points per additional row. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

theorem Failure.bridge (h : Failure F) (m : MaximalSize F M) (a : H ⊂ M) (ne : H.Nonempty) :
    ∃ V ∈ M \ H, ∃ x ∈ V, x ∈ pts H := by
  obtain ⟨W,w,wn⟩ := exists_of_ssubset a
  have sm : near F H ⊂ F := by
    refine ⟨near_sub,?_⟩
    intro g
    obtain ⟨P,p,t⟩ := (near_iff.mp (g (m.1 w))).2
    exact wn (m.2.1 P (a.1 p) W w t ▸ p)
  obtain ⟨L,sub,pk,C,c,ct,e⟩ := h.rest _ sm
  have cross : ∃ V ∈ M \ H, ∃ X ∈ L, Touch V X := by
    by_contra! deny
    have sep : Apart (M \ H) L := deny
    have p : Packed (M \ H) := fun _ x _ y =>
      m.2.1 _ (mem_sdiff.mp x).1 _ (mem_sdiff.mp y).1
    have b := m.2.2 _ (union_subset (sdiff_subset.trans m.1) (sub.trans sm.1)) (sep.combine p pk)
    rw [card_union_of_disjoint sep.disjoint,card_sdiff_of_subset a.1] at b
    exact h.neighbourhood (a.1.trans m.1) (fun _ x _ y => m.2.1 _ (a.1 x) _ (a.1 y))
      ne c (by omega) (fun X x Y y j => ct _ (near_iff.mpr ⟨x,Y,y,j⟩))
  obtain ⟨V,v,X,x,t⟩ := cross
  obtain ⟨P,p,j⟩ := (near_iff.mp (sub x)).2
  have ix := h.sz X (sm.1 (sub x))
  obtain ⟨A,u,r,s⟩ := t.symm.common (k:=2) ix
  obtain ⟨B,k,y,z⟩ := j.symm.common (k:=2) ix
  have pos : 0 < (A ∩ B).card := by
    have := card_union_add_card_inter A B
    have := card_le_card (union_subset r y)
    omega
  obtain ⟨x',l⟩ := card_pos.mp pos
  exact ⟨V,v,x',s (mem_inter.mp l).1,point_iff.mpr ⟨_,p,z (mem_inter.mp l).2⟩⟩

theorem Failure.connected_size (h : Failure F) (m : MaximalSize F M) :
    (pts M).card ≤ 2*M.card+1 := by
  classical
  rcases M.eq_empty_or_nonempty with emp|ne
  · simp [emp,pts]
  let S := M.powerset.filter fun R => R.Nonempty ∧ (pts R).card ≤ 2*R.card+1
  have non : S.Nonempty := by
    obtain ⟨U,u⟩ := ne
    exact ⟨{U},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr u),
      singleton_nonempty _,by simp [pts,h.sz _ (m.1 u)]⟩⟩
  obtain ⟨H,j,k⟩ := exists_max_image S Finset.card non
  obtain ⟨sub,hn,bound⟩ := mem_filter.mp j
  have incl := mem_powerset.mp sub
  by_cases eq : H = M
  · rwa [←eq]
  obtain ⟨V,v,x,xv,xh⟩ := h.bridge m (Finset.ssubset_iff_subset_ne.mpr ⟨incl,eq⟩) hn
  obtain ⟨vm,out⟩ := mem_sdiff.mp v
  have g : insert V H ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset vm incl),insert_nonempty _ _,?_⟩
    rw [card_insert_of_notMem out,show pts (insert V H) = V ∪ pts H by simp [pts]]
    have pos := card_pos.mpr (show (V ∩ pts H).Nonempty from ⟨x,mem_inter.mpr ⟨xv,xh⟩⟩)
    have sum := card_union_add_card_inter V (pts H)
    have count := h.sz _ (m.1 vm)
    omega
  have := k _ g
  rw [card_insert_of_notMem out] at this
  omega

end Sauer.Links
