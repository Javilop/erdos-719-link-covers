import Numbers

/- Reduction by a packing whose closed neighbourhood is cheap. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

structure Failure (F : Family α) : Prop where
  sz : Uniform 3 F
  fail : ¬Paid 2 F
  rest : ∀ H ⊂ F, Paid 2 H

def near (F M : Family α) := by
  classical
  exact F.filter fun T => ∃ U ∈ M, Touch U T

theorem near_iff : T ∈ near F M ↔ T ∈ F ∧ ∃ U ∈ M, Touch U T := by
  classical
  exact mem_filter

theorem near_sub : near F M ⊆ F := fun _ h => (near_iff.mp h).1

theorem Failure.neighbourhood (h : Failure F) (sub : M ⊆ F) (pk : Packed M) (ne : M.Nonempty)
    (u : Uniform 2 C) (price : C.card ≤ 2*M.card)
    (cover : ∀ T ∈ F, ∀ U ∈ M, Touch U T → Pays C T) : False := by
  let R := F \ near F M
  have sm : R ⊂ F := by
    refine ⟨sdiff_subset,?_⟩
    intro w
    obtain ⟨U,j⟩ := ne
    exact (mem_sdiff.mp (w (sub j))).2 (near_iff.mpr ⟨sub j,U,j,self_touch _⟩)
  obtain ⟨N,n,p,D,d,b,e⟩ := h.rest _ sm
  have sep : Apart M N := fun U i T t k =>
    (mem_sdiff.mp (n t)).2 (near_iff.mpr ⟨sm.1 (n t),U,i,k⟩)
  apply h.fail
  apply pack_glue sub (n.trans sm.1) sep pk p
  refine ⟨C ∪ D,fun _ x => (mem_union.mp x).elim (u _) (d _),?_,?_⟩
  · intro T t
    by_cases w : T ∈ near F M
    · obtain ⟨U,i,l⟩ := (near_iff.mp w).2
      exact (cover T t U i l).mono subset_union_left
    exact Pays.mono (b _ (mem_sdiff.mpr ⟨t,w⟩)) subset_union_right
  exact (card_union_le _ _).trans (by omega)

theorem Failure.one (h : Failure F) (t : T ∈ F) {A B : Finset α}
    (a : A.card = 2) (b : B.card = 2)
    (cover : ∀ P ∈ F, Touch T P → A ⊆ P ∨ B ⊆ P) : False := by
  apply h.neighbourhood (singleton_subset_iff.mpr t) (by simp [Packed]) (singleton_nonempty _) (C:={A,B})
  · intro E x
    simp only [mem_insert,mem_singleton] at x
    rcases x with rfl|rfl <;> assumption
  · have l := card_insert_le A {B}
    rw [card_singleton] at l ⊢
    omega
  intro P p X x w
  rw [mem_singleton.mp x] at w
  rcases cover _ p w with l|l
  · exact ⟨A,by simp,l⟩
  exact ⟨B,by simp,l⟩

theorem Failure.two_tips (h : Failure F) (t : T ∈ F)
    {x y : α} (xt : x ∈ T) (yt : y ∈ T) :
    ∃ P ∈ F, x ∈ P ∧ y ∈ P ∧ P ≠ T := by
  by_contra denial
  apply h.one t (A:=T.erase x) (B:=T.erase y)
  · rw [card_erase_of_mem xt,h.sz _ t]
  · rw [card_erase_of_mem yt,h.sz _ t]
  intro P p k
  by_cases a : x ∈ P
  · by_cases b : y ∈ P
    · have eq : P = T := Classical.byContradiction fun n => denial ⟨P,p,a,b,n⟩
      subst P; exact .inl (erase_subset _ _)
    exact .inr (k.side yt b)
  exact .inl (k.side xt a)

end Sauer.Links
