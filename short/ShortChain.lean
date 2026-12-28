import Bridge

/- A common set of finite hypotheses for the ordinary and deletion bounds. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links.Short

/-- Only families with a spanning maximum packing can reach the searches. -/
def Exclude (r lo hi : ℕ) : Prop :=
  ∀ H M : Family (Fin 19), Failure H → MaximalSize H M → pts H = pts M →
    M.card = r → lo ≤ (pts H).card → (pts H).card ≤ hi → False

def BaseCases : Prop :=
  (∀ r : ℕ, 3 ≤ r → r ≤ 7 → Exclude r 0 (2*r+1)) ∧ Exclude 8 0 10

def RemainingEight : Prop := Exclude 8 11 17

def LowNine : Prop := Exclude 9 0 12

def HighNine : Prop := Exclude 9 13 19

theorem at_most_two {H : Family (Fin 19)} (bad : Failure H) (p : nup H ≤ 2) : False := by
  have bound := support_bound bad
  let k := nup H
  obtain ⟨A,a,c⟩ := exists_subset_card_eq (min_le_right k (pts H).card)
  let B := pts H \ A
  have lim : (pts H).card ≤ 2*k+1 := bound
  have n : B.card ≤ k+1 := by unfold B; rw [card_sdiff_of_subset a]; omega
  have m : A.card ≤ k := by omega
  have e : k.choose 2 + (k+1).choose 2 ≤ 2*k := by
    have q : k ≤ 2 := p
    have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases h with z|z|z <;> rw [z] <;> decide
  let C := A.powersetCard 2 ∪ B.powersetCard 2
  have s : C.card ≤ 2*k := by
    refine (card_union_le _ _).trans ?_
    rw [card_powersetCard, card_powersetCard]
    exact (Nat.add_le_add (Nat.choose_le_choose 2 m) (Nat.choose_le_choose 2 n)).trans e
  apply bad.fail
  apply (paid_iff bad.sz).mpr
  refine tau_le ⟨C,?_,?_,s⟩
  · intro U u
    rcases mem_union.mp u with h|h <;> exact (mem_powersetCard.mp h).2
  intro T x
  obtain ⟨U,u,f,z⟩ := triple_split (bad.sz T x) A
  refine ⟨U,?_,f⟩
  rcases z with z|z
  · exact mem_union_left _ (mem_powersetCard.mpr ⟨z,u⟩)
  have y : U ⊆ B := fun _ h => mem_sdiff.mpr
    ⟨inside_pts _ x (f h),(mem_sdiff.mp (z h)).2⟩
  exact mem_union_right _ (mem_powersetCard.mpr ⟨y,u⟩)

theorem ordinary (base : BaseCases) (eight : RemainingEight)
    (low : LowNine) (high : HighNine) : NineCheck := by
  intro H sz cap
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_contra denial
    have fail : Failure H := by
      refine ⟨sz,denial,?_⟩
      intro A a
      exact ih A a (fun _ x => sz _ (a.1 x)) (fun _ k => cap _ (k.trans a.1))
    have points := support_bound fail
    have limit := nup_bound.mp cap
    obtain ⟨M,best⟩ := best_exists H
    have span := spanning fail best
    have size := max_nup best.m
    by_cases small : nup H ≤ 2
    · exact at_most_two fail small
    by_cases seven : nup H ≤ 7
    · exact base.1 (nup H) (by omega) seven H M fail best.m span size.symm (Nat.zero_le _) points
    by_cases e : nup H = 8
    · by_cases s : (pts H).card ≤ 10
      · exact base.2 H M fail best.m span (by omega) (Nat.zero_le _) s
      exact eight H M fail best.m span (by omega) (by omega) (by omega)
    by_cases t : (pts H).card ≤ 12
    · exact low H M fail best.m span (by omega) (Nat.zero_le _) t
    exact high H M fail best.m span (by omega) (by omega) (by omega)

theorem all_four (base : BaseCases) (eight : RemainingEight)
    (low : LowNine) (high : HighNine) : TenCheck ∧ SevenCheck ∧ EightCheck ∧ NineCheck := by
  have result := ordinary base eight low high
  refine ⟨?_, ?_, ?_, result⟩
  · intro H sz
    apply nine_pays_ten (nine_transfer result) H sz
    simpa using (Finset.card_le_univ (pts H))
  · intro H sz cap
    exact nine_transfer result _ sz (fun M m p => (cap M m p).trans (by decide))
  · intro H sz cap
    exact nine_transfer result _ sz (fun M m p => (cap M m p).trans (by decide))

end Sauer.Links.Short

#print axioms Sauer.Links.Short.at_most_two
#print axioms Sauer.Links.Short.ordinary
#print axioms Sauer.Links.Short.all_four
