import Near

/- Extension criterion for packings in a triple link. This part is independent of graph enumeration. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

/-- A matching can be deleted, possibly as part of a larger matching,
    while keeping the residual graph free of reductions. -/
def Rich (G : Family α) : Prop :=
  ∀ J ⊆ G, Packed J → (tau 1 (G \ J) ≤ J.card + 2 ∨ J.card = 1) →
    ∃ K ⊆ G, J ⊆ K ∧ Packed K ∧ NoLinkReduction 1 (G \ K)

theorem one_price (sz : Uniform 3 F) (s : M ⊆ F) (a : M.card = 1) :
    tau 2 (near F M) ≤ 3 := by
  obtain ⟨U,rfl⟩ := card_eq_one.mp a
  have u := sz U (s (mem_singleton_self U))
  refine tau_le ⟨faces U,face_card u,?_,card_image_le.trans (le_of_eq u)⟩
  intro T t
  obtain ⟨_,X,x,h⟩ := near_iff.mp t
  rw [mem_singleton.mp x] at h
  exact face_buys u h

theorem cone_price (sz : Uniform 3 F) (sub : M ⊆ Link v F)
    (cheap : tau 1 (Link v F \ M) ≤ M.card + 2 ∨ M.card = 1) :
    tau 2 (near F (M.image (insert v))) ≤ 2*M.card+2 := by
  let P := M.image (insert v)
  have pm : P ⊆ F := image_subset_iff.mpr fun _ x => (at_link.mp (sub x)).2
  rcases cheap with cheap|one
  · have h : Uniform 3 (near F P) := fun _ z => sz _ (near_sub z)
    have link : M ⊆ Link v (near F P) := by
      intro U u
      exact at_link.mpr ⟨(at_link.mp (sub u)).1,in_near pm (mem_image_of_mem (insert v) u)⟩
    have s : Link v (near F P) \ M ⊆ Link v F \ M :=
      sdiff_subset_sdiff (link_sub near_sub) (Subset.refl _)
    have nil : Covers (Residue v (near F P) M) ∅ := by
      intro X x
      obtain ⟨t,n,l⟩ := at_residue.mp x
      obtain ⟨u,Y,y,ct⟩ := near_iff.mp t
      have no : X ∈ Residue v F M := at_residue.mpr ⟨u,n,l⟩
      exact (cone_apart sub (Subset.refl _) Y y X no ct).elim
    obtain ⟨C,u,w,price⟩ := tau_witness (r:=1) (F:=Link v F \ M)
      (fun _ x => at_link_size sz _ (mem_sdiff.mp x).1)
    obtain ⟨B,e,k,l⟩ := combine_cost h link u (fun _ x => w _ (s x))
      (fun _ x => (notMem_empty _ x).elim) nil
    have cost := tau_le ⟨B,e,k,l⟩
    rw [card_empty] at cost
    change tau 2 (near F P) ≤ _ at cost
    change tau 2 (near F P) ≤ 2*M.card+2
    omega
  · exact (one_price sz pm ((cone_size sub).trans one)).trans (by omega)

theorem grow (sz : Uniform 3 F) (low : UpToNine α) (high : 21 ≤ tau 2 F)
    (ten : nup F = 10) (sub : M ⊆ F) (pk : Packed M)
    (pay : tau 2 (near F M) ≤ 2*M.card+2) :
    ∃ P, M ⊆ P ∧ MaximalSize F P := by
  let R := F \ near F M
  have eq : nup F ≤ M.card + nup R := by
    by_contra! a
    have sr : Uniform 3 R := fun _ t => sz _ (mem_sdiff.mp t).1
    have hs : Uniform 3 (near F M) := fun _ h => sz _ (near_sub h)
    have short := (paid_iff sr).mp (low _ sr (nup_bound.mpr (by omega)))
    have all : F ⊆ near F M ∪ R := by
      intro T t
      by_cases x : T ∈ near F M
      · exact mem_union_left _ x
      exact mem_union_right _ (mem_sdiff.mpr ⟨t,x⟩)
    have := tau_join hs sr all
    omega
  obtain ⟨N,n⟩ := pack_exists R
  have sep := near_apart.mono (Subset.refl M) n.1
  refine ⟨M ∪ N,subset_union_left,union_subset sub (n.1.trans sdiff_subset),
    sep.combine pk n.2.1,?_⟩
  intro X x y
  rw [card_union_of_disjoint sep.disjoint]
  rw [max_nup n] at eq
  exact (nup_ge x y).trans eq

theorem link_diff (F M : Family α) (v : α) : Link v (F \ M) = Link v F \ Link v M := by
  ext T
  simp only [at_link,mem_sdiff]
  tauto

theorem rich_of_ten (sz : Uniform 3 F) (low : UpToNine α) (high : 21 ≤ tau 2 F)
    (ten : nup F = 10) (res : ∀ P, MaximalSize F P → 21 ≤ tau 2 (F \ P)) (v : α) :
    Rich (Link v F) := by
  intro M sub pk cheap
  have pm : M.image (insert v) ⊆ F :=
    image_subset_iff.mpr fun _ x => (at_link.mp (sub x)).2
  have pay := cone_price sz sub cheap
  obtain ⟨P,w,m⟩ := grow sz low high ten pm (cone_pack sub pk) (by rwa [cone_size sub])
  refine ⟨Link v P, link_sub m.1,?_,link_packed m.2.1,?_⟩
  · intro U u
    exact at_link.mpr ⟨(at_link.mp (sub u)).1,w (mem_image_of_mem (insert v) u)⟩
  have su : Uniform 3 (F \ P) := fun _ t => sz _ (mem_sdiff.mp t).1
  have lt : nup (F \ P) ≤ 10 := (nup_mono sdiff_subset).trans ten.le
  have fail : 2 * nup (F \ P) < tau 2 (F \ P) := by have := res P m; omega
  rw [←link_diff]
  apply NoReduction.lower (forbid su fail ?_) su
  intro H h r
  exact low H (fun _ t => su _ (h t)) (nup_bound.mpr (by omega))


end Sauer.Links
