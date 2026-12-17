import Contacts

/- A cover and a packing that pay for each other.  This formulation avoids
   having to track which maximum packing is chosen in a link. -/
set_option autoImplicit false
open Finset
namespace Sauer.Small
variable {α : Type*} [DecidableEq α] {F G A B M N : Family α} {r b : ℕ}

def Paid (r : ℕ) (F : Family α) : Prop :=
  ∃ M ⊆ F, Packed M ∧ Desired F M r

def Apart (A B : Family α) : Prop :=
  ∀ U ∈ A, ∀ V ∈ B, ¬ Touch U V

def Connected (F : Family α) : Prop :=
  ¬ ∃ A B, F = A ∪ B ∧ A.Nonempty ∧ B.Nonempty ∧ Apart A B

def Limited (b : ℕ) (F : Family α) : Prop :=
  ∀ M ⊆ F, Packed M → M.card ≤ b

def FourBound (α : Type*) [DecidableEq α] (b : ℕ) : Prop :=
  ∀ F : Family α, Uniform 4 F → Limited b F → Paid 3 F

theorem Apart.disjoint (h : Apart A B) : Disjoint A B :=
  disjoint_left.mpr fun U hU hV => h U hU U hV (self_touch U)

theorem Apart.mono (h : Apart A B) (ma : M ⊆ A) (nb : N ⊆ B) : Apart M N :=
  fun U u V v => h U (ma u) V (nb v)

theorem Apart.combine (h : Apart M N) (pm : Packed M) (pn : Packed N) :
    Packed (M ∪ N) := by
  intro U u V v t
  rcases mem_union.mp u with u | u <;> rcases mem_union.mp v with v | v
  · exact pm _ u _ v t
  · exact (h _ u _ v t).elim
  · exact (h _ v _ u t.symm).elim
  · exact pn _ u _ v t

theorem pack_glue (hf : M ⊆ F) (hg : N ⊆ F) (sep : Apart M N)
    (pm : Packed M) (pn : Packed N)
    (cov : ∃ C : Family α, Uniform r C ∧ Covers F C ∧ C.card ≤ r * (M.card+N.card)) :
    Paid r F := by
  refine ⟨M ∪ N,union_subset hf hg,sep.combine pm pn,?_⟩
  rw [Desired,card_union_of_disjoint sep.disjoint]
  exact cov

theorem Paid.combine (pa : Paid r A) (pb : Paid r B) (sep : Apart A B) :
    Paid r (A ∪ B) := by
  obtain ⟨M,ma,pm,C,uc,cc,sc⟩ := pa
  obtain ⟨N,nb,pn,D,ud,dd,sd⟩ := pb
  apply pack_glue (ma.trans subset_union_left) (nb.trans subset_union_right)
    (sep.mono ma nb) pm pn
  refine ⟨C ∪ D,?_,?_,?_⟩
  · intro U u
    exact (mem_union.mp u).elim (uc U) (ud U)
  · intro U u
    exact (mem_union.mp u).elim (fun ha => Pays.mono (cc U ha) subset_union_left)
      (fun hb => Pays.mono (dd U hb) subset_union_right)
  · rw [Nat.mul_add]
    exact (card_union_le C D).trans (Nat.add_le_add sc sd)

theorem FourBound.components (law : FourBound α b) (sz : Uniform 4 F)
    (cap : ∀ G ⊆ F, Connected G → Limited b G) : Paid 3 F := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases c : Connected F
    · exact law F sz (cap F (Subset.refl _) c)
    unfold Connected at c
    obtain ⟨A,B,rfl,ha,hb,ab⟩ := not_not.mp c
    have sa : A ⊆ A ∪ B := subset_union_left
    have sb : B ⊆ A ∪ B := subset_union_right
    have card := card_union_of_disjoint ab.disjoint
    have posA := card_pos.mpr ha
    have posB := card_pos.mpr hb
    exact Paid.combine
      (ih A ⟨sa,by
        intro h
        have := card_le_card h
        omega⟩ (fun U u => sz U (sa u)) (fun G g => cap G (g.trans sa)))
      (ih B ⟨sb,by
        intro h
        have := card_le_card h
        omega⟩ (fun U u => sz U (sb u)) (fun G g => cap G (g.trans sb))) ab

end Sauer.Small
