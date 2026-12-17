import Positions
import CodeTable

/- Replace every row touching the uncovered set, then insert it. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

theorem Place.law [Inhabited α] (z : Place F M T) :
    ChoiceLaw (contacts M T) (optionsFor F M T) := by
  constructor
  · intro a i b j ab p x q r y w t u
    obtain ⟨h,g⟩ := pair_unique (z.other i j ab x)
      (z.conflict i j ab x y t) (z.conflict i j ab x w u)
    exact (z.shape j y).alt.equal (z.shape j w).alt h g
  · intro a i b j c k d o ab ac ad bc bd cd p q r s x y w l t u h
    obtain ⟨x₁,y₁⟩ := z.names j k bc
    obtain ⟨x₂,y₂⟩ := z.names j o bd
    obtain ⟨x₃,y₃⟩ := z.names k o cd
    exact three_impossible x₁ x₂ x₃ y₁ y₂ y₃ (z.conflict i j ab x y t)
      (z.conflict i k ac x w u) (z.conflict i o ad x l h)
  intro a i b j c k ab ac bc p q r q' r' x y w y' w' t u _ _
  obtain ⟨x₁,y₁⟩ := z.names i j ab
  obtain ⟨x₂,y₂⟩ := z.names i k ac
  obtain ⟨x₃,y₃⟩ := z.names j k bc
  obtain ⟨g,f⟩ := survivors x₁ x₂ x₃ y₁ y₂ y₃ (z.adjacent j y' y) (z.adjacent k w' w)
    (z.shape j y').core.2 (z.shape j y').tip.2 (z.shape k w').core.2 (z.shape k w').tip.2
    (z.conflict i j ab x y t) (z.conflict i k ac x w u)
  refine ⟨fun e => g (z.conflict j k bc y' w' e),?_⟩
  intro d o ad bd cd s l m n ht hu
  obtain ⟨u₁,v₁⟩ := z.names o i (Ne.symm ad)
  obtain ⟨u₂,v₂⟩ := z.names o j (Ne.symm bd)
  obtain ⟨u₃,v₃⟩ := z.names o k (Ne.symm cd)
  obtain ⟨a,b⟩ := f _ _ _ _ _ _ u₁ u₂ u₃ v₁ v₂ v₃ (z.adjacent o m n)
    (z.conflict j o bd y' m ht) (z.conflict k o cd w' n hu)
  exact (z.shape o m).alt.equal (z.shape o n).alt a b

theorem Place.impossible (z : Place F M T) (yes : Answer (contacts M T) (optionsFor F M T)) :
    False := by
  obtain ⟨f,ok,sep⟩ := yes
  let S := contacts M T
  have sm : S ⊆ M := fun _ h => (in_contact.mp h).1
  let N := S.image f
  have np : Packed N := by
    intro X x Y y h
    obtain ⟨U,u,rfl⟩ := mem_image.mp x
    obtain ⟨V,v,rfl⟩ := mem_image.mp y
    by_cases e : U = V
    · rw [e]
    exact (sep _ u _ v e h).elim
  have size : N.card = S.card := by
    apply card_image_of_injOn
    intro U u V v e
    by_contra n
    exact sep _ u _ v n (by rw [e];exact self_touch _)
  have no : Apart (M \ S) N := by
    intro U h X x t
    obtain ⟨V,v,rfl⟩ := mem_image.mp x
    obtain ⟨u,g⟩ := mem_sdiff.mp h
    exact g (((ok _ v).1.only _ u t).symm ▸ v)
  have pk : Packed (M \ S) := fun _ x _ y => z.m.2.1 _ (mem_sdiff.mp x).1 _ (mem_sdiff.mp y).1
  have far : ∀ X ∈ (M \ S) ∪ N, ¬Touch X T := by
    intro X h t
    rcases mem_union.mp h with e|e
    · exact (mem_sdiff.mp e).2 (in_contact.mpr ⟨(mem_sdiff.mp e).1,t⟩)
    obtain ⟨U,u,rfl⟩ := mem_image.mp e
    exact (ok _ u).2 t.symm
  have nsub : N ⊆ F := image_subset_iff.mpr fun _ h => (ok _ h).1.mem
  have count := z.m.2.2 _ (insert_subset z.t (union_subset (sdiff_subset.trans z.m.1) nsub))
    ((no.combine pk np).add far)
  have t0 : T ∉ (M \ S) ∪ N := fun h => far T h (self_touch _)
  rw [card_insert_of_notMem t0,card_union_of_disjoint no.disjoint,
    card_sdiff_of_subset sm,size] at count
  omega

theorem Place.augment (z : Place F M T)
    (ex : ∀ U ∈ contacts M T, Two (optionsFor F M T U) ∨ ∃ P,
      optionsFor F M T U P ∧ Quiet (contacts M T) (optionsFor F M T) U P) : False := by
  obtain ⟨v,_⟩ := card_pos.mp (show 0 < T.card by rw [z.sz _ z.t];decide)
  let : Inhabited α := ⟨v⟩
  exact z.impossible (including_quiet z.law z.four ex)

end Sauer.Links
