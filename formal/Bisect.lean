import Nine

/- The reduction on ten points needs no extra finite hypothesis once NineCheck holds. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

theorem triple_split (t : T.card = 3) (A : Finset α) :
    ∃ B, B.card = 2 ∧ B ⊆ T ∧ (B ⊆ A ∨ B ⊆ T \ A) := by
  by_cases a : 2 ≤ (T ∩ A).card
  · obtain ⟨B,h,c⟩ := exists_subset_card_eq a
    exact ⟨B,c,h.trans inter_subset_left,Or.inl (h.trans inter_subset_right)⟩
  have := card_sdiff_add_card_inter T A
  obtain ⟨B,h,c⟩ := exists_subset_card_eq (show 2 ≤ (T \ A).card by omega)
  exact ⟨B,c,h.trans sdiff_subset,Or.inr h⟩

theorem pair_bisect (sz : Uniform 3 H) (lim : (pts H).card ≤ 10) : tau 2 H ≤ 20 := by
  obtain ⟨A,a,c⟩ := exists_subset_card_eq (min_le_right 5 (pts H).card)
  let B := pts H \ A
  have n : B.card ≤ 5 := by unfold B; rw [card_sdiff_of_subset a]; omega
  have p : A.card ≤ 5 := by omega
  let C := A.powersetCard 2 ∪ B.powersetCard 2
  have s : C.card ≤ 20 := by
    refine (card_union_le _ _).trans ?_
    rw [card_powersetCard,card_powersetCard]
    exact (Nat.add_le_add (Nat.choose_le_choose 2 p)
      (Nat.choose_le_choose 2 n)).trans (by decide)
  refine tau_le ⟨C,?_,?_,s⟩
  · intro U u
    rcases mem_union.mp u with h|h <;> exact (mem_powersetCard.mp h).2
  intro T x
  obtain ⟨U,u,f,z⟩ := triple_split (sz T x) A
  refine ⟨U,?_,f⟩
  rcases z with z|z
  · exact mem_union_left _ (mem_powersetCard.mpr ⟨z,u⟩)
  have y : U ⊆ B := fun _ h => mem_sdiff.mpr
    ⟨inside_pts _ x (f h),(mem_sdiff.mp (z h)).2⟩
  exact mem_union_right _ (mem_powersetCard.mpr ⟨y,u⟩)

theorem nine_pays_ten (low : UpToNine α) : WeakTriples α 10 := by
  intro H sz l
  have z : Paid 2 H := by
    by_cases q : nup H ≤ 9
    · exact low _ sz (nup_bound.mpr q)
    exact (paid_iff sz).mpr ((pair_bisect sz l).trans (by omega))
  obtain ⟨M,sub,pk,C,u,hit,c⟩ := z
  exact ⟨M,sub,pk,C,u,fun _ x => hit _ (mem_sdiff.mp x).1,c⟩


end Sauer.Links
