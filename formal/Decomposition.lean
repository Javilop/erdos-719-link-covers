import Statement
import Contacts
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/- Direct passage from a cover of simplices to the requested decomposition.
   The face family and maximum packing are used in the original ground set. -/
set_option autoImplicit false
open Finset
namespace Sauer
variable {n r : ℕ} {H M F : Family (Fin n)}

def simplices (H : Family (Fin n)) (r : ℕ) :=
  ((univ : Finset (Fin n)).powersetCard (r+1)).filter (fun U => U.powersetCard r ⊆ H)

theorem simplex {U : Finset (Fin n)} :
    U ∈ simplices H r ↔ U.card = r+1 ∧ U.powersetCard r ⊆ H := by
  simp [simplices,mem_powersetCard]

theorem after_cover {C : Family (Fin n)} (h : H.IsUniform r)
    (hc : Uniform r C) (hit : Covers (simplices H r) C) :
    H.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) + C.card := by
  classical
  have ok : ¬ (H \ C).ContainsCompleteHypergraph r (r+1) := by
    rintro ⟨U,hu,hsub⟩
    obtain ⟨E,he,hE⟩ := hit U (simplex.mpr ⟨hu,hsub.trans sdiff_subset⟩)
    exact (mem_sdiff.mp (hsub (mem_powersetCard.mpr ⟨hE,hc _ he⟩))).2 he
  have gen : ∀ P : Family (Fin n) → Prop, P (H \ C) →
      (H \ C).card ≤ Hypergraph.extremalNumber n r P := by
    intro P hp
    unfold Hypergraph.extremalNumber
    apply Finset.le_sup (f:=Finset.card)
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hp⟩
    exact fun E he => mem_powersetCard.mpr ⟨subset_univ E,h E (mem_sdiff.mp he).1⟩
  have small : (H \ C).card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) :=
    gen (fun H => ¬ H.ContainsCompleteHypergraph r (r+1)) ok
  have a := card_sdiff_add_card_inter H C
  have b := card_le_card (show H ∩ C ⊆ C from inter_subset_right)
  omega

theorem partition_of_packing (h : H.IsUniform r) (sub : M ⊆ simplices H r)
    (p : Packed M) :
    ∃ D, H.IsCompleteHypergraphDecomposition r D ∧ D.card + r*M.card ≤ H.card := by
  let Z := M.biUnion (fun U => U.powersetCard r)
  have size := fun U hu => (simplex.mp (sub (show U ∈ M from hu))).1
  have hz : Z ⊆ H := by
    apply biUnion_subset.mpr
    exact fun U hu => (simplex.mp (sub hu)).2
  have dis : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun U => U.powersetCard r) := by
    intro U hu V hv ne
    apply disjoint_left.mpr
    intro c cu cv
    obtain ⟨us,ur⟩ := mem_powersetCard.mp cu
    obtain ⟨vs,_⟩ := mem_powersetCard.mp cv
    have eq := (size _ hu).trans (size _ hv).symm
    exact ne (p _ hu _ hv (touching_face eq (by rw [ur,size _ hu]) us vs))
  have zcard : Z.card = M.card * (r+1) := by
    unfold Z
    rw [card_biUnion dis]
    have eq : ∀ U ∈ M, (U.powersetCard r).card = r+1 := by
      intro U hu
      rw [card_powersetCard,size U hu,Nat.choose_succ_self_right]
    rw [sum_congr rfl eq,sum_const,smul_eq_mul]
  let L := H \ Z
  let D := M ∪ L
  have stand : ∀ A ∈ L, ∀ B ∈ A.powersetCard r, B = A := by
    intro A ha B hb
    obtain ⟨s,e⟩ := mem_powersetCard.mp hb
    exact eq_of_subset_of_card_le s (le_of_eq ((h _ (mem_sdiff.mp ha).1).trans e.symm))
  have owner : ∀ A ∈ L, ∀ U ∈ D, ∀ E ∈ A.powersetCard r, E ∈ U.powersetCard r → A = U := by
    intro A ha U hu E hea heu
    have ea := stand A ha E hea
    subst E
    rcases mem_union.mp hu with hm|hl
    · exact False.elim ((mem_sdiff.mp ha).2 (mem_biUnion.mpr ⟨U,hm,heu⟩))
    · exact stand U hl A heu
  refine ⟨D,⟨?_,?_,?_⟩,?_⟩
  · intro U hu
    exact (mem_union.mp hu).elim (fun hm => Or.inr (size _ hm))
      (fun hl => Or.inl (h _ (mem_sdiff.mp hl).1))
  · ext E
    constructor
    · intro he
      by_cases ez : E ∈ Z
      · obtain ⟨U,hu,inc⟩ := mem_biUnion.mp ez
        exact mem_biUnion.mpr ⟨U,mem_union_left _ hu,inc⟩
      · exact mem_biUnion.mpr ⟨E,mem_union_right _ (mem_sdiff.mpr ⟨he,ez⟩),
          mem_powersetCard.mpr ⟨Subset.rfl,h E he⟩⟩
    · intro he
      obtain ⟨U,hu,inc⟩ := mem_biUnion.mp he
      rcases mem_union.mp hu with hm|hl
      · exact (simplex.mp (sub hm)).2 inc
      · exact (stand U hl E inc).symm ▸ (mem_sdiff.mp hl).1
  · intro U hu V hv ne
    apply disjoint_left.mpr
    intro E cu cv
    rcases mem_union.mp hu with hm|hl
    · rcases mem_union.mp hv with hm'|hl'
      · exact disjoint_left.mp (dis hm hm' ne) cu cv
      · exact ne (owner _ hl' _ hu E cv cu).symm
    · exact ne (owner _ hl _ hv E cu cv)
  · have dl : D.card ≤ M.card + L.card := card_union_le _ _
    have eq : L.card + Z.card = H.card := card_sdiff_add_card_eq_card hz
    nlinarith

theorem erdos_719_of_cover (h : H.IsUniform r)
    (law : ∀ F M : Family (Fin n), Uniform (r+1) F → MaximalSize F M → Desired F M r) :
    ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) := by
  obtain ⟨P,hp⟩ := pack_exists (simplices H r)
  obtain ⟨C,cc,hit,ct⟩ := law _ _ (fun U hu => (simplex.mp hu).1) hp
  obtain ⟨D,hd,dt⟩ := partition_of_packing h hp.1 hp.2.1
  exact ⟨D,hd,by have := after_cover h cc hit; omega⟩

end Sauer
