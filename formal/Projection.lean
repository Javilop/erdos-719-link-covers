import Numbers

/- Pairs in the projected packing cover everything except the arrivals. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

def arrive (v : α) (F M : Family α) := by
  classical
  exact (Link v F).filter fun T => ∀ R ∈ Link v M, ¬Touch R T

theorem arrives : T ∈ arrive v F M ↔ T ∈ Link v F ∧ ∀ R ∈ Link v M, ¬Touch R T := by
  classical
  exact mem_filter

theorem arrival_sz (sz : Uniform (r+2) F) : Uniform (r+1) (arrive v F M) :=
  fun _ h => at_link_size sz _ (arrives.mp h).1

theorem lower_touch (q : Touch (insert v U) (insert v T)) (a : v ∉ U) (b : v ∉ T) :
    Touch U T := by
  constructor
  · apply le_trans _ q.1
    apply card_le_card
    intro x h
    obtain ⟨xu,xt⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_insert_of_mem xu,fun z =>
      (mem_insert.mp z).elim (fun e => a (e ▸ xu)) xt⟩
  · apply le_trans _ q.2
    apply card_le_card
    intro x h
    obtain ⟨xt,xu⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_insert_of_mem xt,fun z =>
      (mem_insert.mp z).elim (fun e => b (e ▸ xt)) xu⟩

theorem raise_touch (q : Touch U T) (v : α) : Touch (insert v U) (insert v T) := by
  have sm : ∀ X Y : Finset α, insert v X \ insert v Y ⊆ X \ Y := by
    intro X Y z h
    obtain ⟨x,y⟩ := mem_sdiff.mp h
    rw [mem_insert,not_or] at y
    exact mem_sdiff.mpr ⟨(mem_insert.mp x).resolve_left y.1,y.2⟩
  exact ⟨(card_le_card (sm _ _)).trans q.1,(card_le_card (sm _ _)).trans q.2⟩

theorem link_packed (pk : Packed M) : Packed (Link v M) := by
  intro X x Y y h
  obtain ⟨a,b⟩ := at_link.mp x
  obtain ⟨c,d⟩ := at_link.mp y
  have e := congrArg (fun U : Finset α => U.erase v) (pk _ b _ d (raise_touch h v))
  simpa only [erase_insert a,erase_insert c] using e

theorem link_sub (s : M ⊆ F) : Link v M ⊆ Link v F :=
  fun _ h => at_link.mpr ⟨(at_link.mp h).1,s (at_link.mp h).2⟩

theorem arrival_bound (m : MaximalSize F M) (v : α) :
    (Link v M).card + nup (arrive v F M) ≤ nup (Link v F) := by
  obtain ⟨N,n⟩ := pack_exists (arrive v F M)
  have sep : Apart (Link v M) N := fun R x _ y => (arrives.mp (n.1 y)).2 R x
  have sub : N ⊆ Link v F := fun _ h => (arrives.mp (n.1 h)).1
  rw [max_nup n,←card_union_of_disjoint sep.disjoint]
  exact nup_ge (union_subset (link_sub m.1) sub) (sep.combine (link_packed m.2.1) n.2.1)

def faces (U : Finset α) : Family α := U.image (erase U)

theorem face_card (u : U.card = r+1) : Uniform r (faces U) := by
  intro R h
  obtain ⟨x,xu,rfl⟩ := mem_image.mp h
  rw [card_erase_of_mem xu,u]
  omega

theorem face_buys (u : U.card = r+1) (q : Touch U T) : Pays (faces U) T := by
  by_cases sub : U ⊆ T
  · obtain ⟨x,xu⟩ := card_pos.mp (show 0 < U.card by omega)
    exact ⟨_,mem_image_of_mem (erase U) xu,(erase_subset _ _).trans sub⟩
  obtain ⟨x,xu,xt⟩ := not_subset.mp sub
  exact ⟨_,mem_image_of_mem (erase U) xu,q.side xu xt⟩

theorem arrival_price (sz : Uniform (r+2) F) (s : M ⊆ F) (v : α) :
    tau r (Link v F) ≤ (r+1)*(Link v M).card + tau r (arrive v F M) := by
  classical
  obtain ⟨C,c,d,t⟩ := tau_witness (arrival_sz sz (M:=M) (v:=v))
  let D := (Link v M).biUnion faces
  have dsz : Uniform (r+1) (Link v M) := fun _ h => at_link_size sz _ (link_sub s h)
  have cost : D.card ≤ (r+1)*(Link v M).card := calc
    _ ≤ ∑ U ∈ Link v M, (faces U).card := card_biUnion_le
    _ ≤ ∑ _U ∈ Link v M, (r+1) :=
      sum_le_sum fun U u => card_image_le.trans (dsz U u).le
    _ = _ := by simp [Nat.mul_comm]
  refine tau_le ⟨D ∪ C,?_,?_,(card_union_le _ _).trans (Nat.add_le_add cost t)⟩
  · intro E e
    rcases mem_union.mp e with l|m
    · obtain ⟨U,u,incl⟩ := mem_biUnion.mp l
      exact face_card (dsz _ u) E incl
    exact c E m
  intro X x
  by_cases a : ∃ U ∈ Link v M, Touch U X
  · obtain ⟨U,u,k⟩ := a
    exact (face_buys (dsz U u) k).mono ((subset_biUnion_of_mem faces u).trans subset_union_left)
  push Not at a
  exact Pays.mono (d _ (arrives.mpr ⟨x,a⟩)) subset_union_right

theorem arrival_private (m : MaximalSize F M) (sz : Uniform 4 F) (t : T ∈ arrive v F M) :
    ∃ U ∈ M, Private M F U (insert v T) ∧ v ∉ U := by
  obtain ⟨l,a⟩ := arrives.mp t
  obtain ⟨o,w⟩ := at_link.mp l
  have out : insert v T ∉ M :=
    fun z => a _ (at_link.mpr ⟨o,z⟩) (self_touch _)
  have keep : ∀ R ∈ M, Touch R (insert v T) → v ∉ R ∧ T ⊆ R := by
    intro R r q
    have vr : v ∉ R := by
      intro h
      exact a _ (at_link.mpr ⟨notMem_erase v R,by rwa [insert_erase h]⟩)
        (lower_touch (by rwa [insert_erase h]) (notMem_erase _ _) o)
    exact ⟨vr,by simpa only [erase_insert o] using q.symm.side (mem_insert_self _ _) vr⟩
  obtain ⟨U,u,h⟩ := m.hit w
  obtain ⟨n,k⟩ := keep _ u h
  refine ⟨U,u,⟨w,out,h,?_⟩,n⟩
  intro R r g
  have z : T.card = 3 := at_link_size sz _ l
  exact m.2.1 _ r _ u (touching_face (by rw [sz _ (m.1 r),sz _ (m.1 u)])
    (by rw [z,sz _ (m.1 r)]) (keep R r g).2 k)

end Sauer.Links
