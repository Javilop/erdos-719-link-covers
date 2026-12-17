import Contacts
/- Pairing private neighbours to repair deleted faces. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace Sauer.Small
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}

theorem pair_cover (hB : Uniform (r+1) B)
    (ht : ∀ X ∈ B, ∀ Y ∈ B, Touch X Y) :
    ∃ K : Family α, Uniform r K ∧ Covers B K ∧ 2*K.card ≤ B.card + 1 := by
  classical
  induction B using Finset.strongInductionOn with
  | _ X ih =>
    by_cases small : X.card ≤ 1
    · by_cases emp : X = ∅
      · exact ⟨∅,by simp [Uniform],by simp [Covers,emp],by simp⟩
      obtain ⟨U,hu⟩ := nonempty_iff_ne_empty.mpr emp
      obtain ⟨A,ha,s,_⟩ := (self_touch U).common (hB U hu)
      refine ⟨{A},by simpa [Uniform] using ha,?_,?_⟩
      · intro V hv
        rw [card_le_one.mp small V hv U hu]
        exact ⟨A,by simp,s⟩
      · have := card_pos.mpr (show X.Nonempty from ⟨U,hu⟩)
        rw [card_singleton]; omega
    obtain ⟨U,hu,V,hv,ne⟩ := one_lt_card.mp (lt_of_not_ge small)
    obtain ⟨A,ha,s,u⟩ := (ht U hu V hv).common (hB U hu)
    let Y := (X.erase U).erase V
    have vy := mem_erase.mpr ⟨Ne.symm ne,hv⟩
    have sy : Y ⊆ X := (erase_subset _ _).trans (erase_subset _ _)
    have lt : Y ⊂ X := ⟨sy,fun h => notMem_erase V (X.erase U) (h hv)⟩
    obtain ⟨K,hK,cv,sz⟩ := ih Y lt (fun _ hx => hB _ (sy hx))
      (fun _ hx _ hy => ht _ (sy hx) _ (sy hy))
    refine ⟨insert A K,?_,?_,?_⟩
    · intro E he
      rcases mem_insert.mp he with h|h
      · rwa [h]
      · exact hK E h
    · intro E he
      by_cases h : E = U
      · exact ⟨A,mem_insert_self _ _,h.symm ▸ s⟩
      by_cases h' : E = V
      · exact ⟨A,mem_insert_self _ _,h'.symm ▸ u⟩
      obtain ⟨F,hF,sub⟩ := cv E (mem_erase.mpr ⟨h',mem_erase.mpr ⟨h,he⟩⟩)
      exact ⟨F,mem_insert_of_mem hF,sub⟩
    · have hsize : Y.card = X.card-1-1 := by
        rw [show Y = _ from rfl,card_erase_of_mem vy,card_erase_of_mem hu]
      have := card_insert_le A K
      omega

def pending (F M : Family α) (U : Finset α) (K : Family α) : Family α := by
  classical
  exact F.filter fun X => Private M F U X ∧ ¬Pays K X

theorem mem_pending {K : Family α} :
    T ∈ pending F M U K ↔ Private M F U T ∧ ¬Pays K T := by
  classical
  exact mem_filter.trans (and_iff_right_of_imp fun h => h.1.mem)

end Sauer.Small
