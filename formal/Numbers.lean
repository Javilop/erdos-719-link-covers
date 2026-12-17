import WeakLinks
import Pairings

/- Packing and covering numbers, with witnesses. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

def nup (F : Family α) := (pack_exists F).choose.card

theorem max_nup (m : MaximalSize F M) : nup F = M.card := by
  have P := (pack_exists F).choose_spec
  exact le_antisymm (m.2.2 _ P.1 P.2.1) (P.2.2 _ m.1 m.2.1)

theorem nup_ge (a : M ⊆ F) (p : Packed M) : M.card ≤ nup F :=
  (pack_exists F).choose_spec.2.2 _ a p

theorem nup_mono (a : H ⊆ F) : nup H ≤ nup F := by
  obtain ⟨M,hm⟩ := pack_exists H
  rw [max_nup hm]
  exact nup_ge (hm.1.trans a) hm.2.1

theorem nup_bound : Limited b F ↔ nup F ≤ b := by
  obtain ⟨M,m⟩ := pack_exists F
  exact ⟨fun h => (max_nup m).le.trans (h _ m.1 m.2.1),
    fun l _ a p => (nup_ge a p).trans l⟩

def feasible (r : ℕ) (F : Family α) (n : ℕ) :=
  ∃ C : Family α, Uniform r C ∧ Covers F C ∧ C.card ≤ n

def tau (r : ℕ) (F : Family α) : ℕ := by
  classical
  exact if h : ∃ n, feasible r F n then Nat.find h else 0

omit [LinearOrder α] in
theorem tau_le (ok : feasible r F b) : tau r F ≤ b := by
  classical
  have h : ∃ n, feasible r F n := ⟨_,ok⟩
  rw [tau, dif_pos h]
  exact Nat.find_min' h ok

theorem tau_witness (ok : Uniform (r+1) F) : feasible r F (tau r F) := by
  classical
  let C := (pts F).powersetCard r
  have h : ∃ n, feasible r F n := by
    refine ⟨C.card,C,fun _ x => (mem_powersetCard.mp x).2,?_,le_rfl⟩
    intro U u
    obtain ⟨A,a,s,_⟩ := (self_touch _).common (ok _ u)
    exact ⟨A,mem_powersetCard.mpr ⟨s.trans (fun x z => point_iff.mpr ⟨_,u,z⟩),a⟩,s⟩
  rw [tau,dif_pos h]
  exact Nat.find_spec h

theorem paid_iff (sz : Uniform (r+1) F) :
    Paid r F ↔ tau r F ≤ r * nup F := by
  constructor
  · rintro ⟨M,sub,p,cover⟩
    exact (tau_le cover).trans (Nat.mul_le_mul_left _ (nup_ge sub p))
  · intro l
    obtain ⟨M,hm⟩ := pack_exists F
    obtain ⟨C,c,d,t⟩ := tau_witness sz
    rw [max_nup hm] at l
    exact ⟨M,hm.1,hm.2.1,C,c,d,t.trans l⟩

theorem tau_mono (sub : H ⊆ F) (sz : Uniform (r+1) F) : tau r H ≤ tau r F := by
  obtain ⟨C,c,d,t⟩ := tau_witness sz
  exact tau_le ⟨C,c,fun _ z => d _ (sub z),t⟩

theorem tau_join (u : Uniform (r+1) F) (w : Uniform (r+1) H)
    (sub : M ⊆ F ∪ H) : tau r M ≤ tau r F + tau r H := by
  obtain ⟨C,c,d,t⟩ := tau_witness u
  obtain ⟨D,e,f,s⟩ := tau_witness w
  refine tau_le ⟨C ∪ D,fun _ z => (mem_union.mp z).elim (c _) (e _),
    ?_,(card_union_le _ _).trans (Nat.add_le_add t s)⟩
  intro X x
  exact (mem_union.mp (sub x)).elim (fun h => Pays.mono (d _ h) subset_union_left)
    (fun h => Pays.mono (f _ h) subset_union_right)

theorem greedy (sz : Uniform (r+1) F) : 2 * tau r F ≤ F.card + nup F := by
  classical
  induction F using Finset.strongInductionOn with
  | _ X ih =>
    by_cases p : Packed X
    · have h : tau r X ≤ X.card := by
        have h : ∀ U ∈ X, ∃ A : Finset α, A.card = r ∧ A ⊆ U := by
          intro U u
          obtain ⟨A,a,s,_⟩ := (self_touch _).common (sz _ u)
          exact ⟨A,a,s⟩
        choose! f hf sf using h
        refine tau_le ⟨X.image f,?_,fun U u => ⟨_,mem_image_of_mem f u,sf U u⟩,card_image_le⟩
        intro A a
        obtain ⟨U,u,rfl⟩ := mem_image.mp a
        exact hf U u
      have := nup_ge (Subset.refl _) p
      omega
    unfold Packed at p
    push Not at p
    obtain ⟨U,u,V,w,t,ne⟩ := p
    obtain ⟨A,a,s,k⟩ := t.common (sz _ u)
    let Y := (X.erase U).erase V
    have vy := mem_erase.mpr ⟨Ne.symm ne,w⟩
    have sy : Y ⊆ X := (erase_subset _ _).trans (erase_subset _ _)
    have lt : Y ⊂ X := ⟨sy,fun h => notMem_erase V (X.erase U) (h w)⟩
    have uy : Uniform (r+1) Y := fun _ h => sz _ (sy h)
    have h := ih _ lt uy
    have cn := nup_mono sy
    have cy : Y.card = X.card-1-1 := by
      unfold Y
      rw [card_erase_of_mem vy,card_erase_of_mem u]
    have cx := one_lt_card.mpr ⟨U,u,V,w,ne⟩
    obtain ⟨B,hB,cB,l⟩ := tau_witness uy
    have con : tau r X ≤ tau r Y + 1 := by
      refine tau_le ⟨insert A B,?_,?_,(card_insert_le _ _).trans (Nat.add_le_add_right l _)⟩
      · intro E e
        rcases mem_insert.mp e with rfl|e
        · exact a
        exact hB _ e
      · intro E e
        by_cases f : E = U
        · subst E; exact ⟨_,mem_insert_self _ _,s⟩
        by_cases g : E = V
        · subst E; exact ⟨_,mem_insert_self _ _,k⟩
        exact Pays.mono (cB E (mem_erase.mpr ⟨g,mem_erase.mpr ⟨f,e⟩⟩)) (subset_insert _ _)
    omega

end Sauer.Links
