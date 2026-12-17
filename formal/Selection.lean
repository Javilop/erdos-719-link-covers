import Menus

/- Section 11. One fixed choice can affect at most two other rows. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {A B : Menu α} {S X : Family α} {a b c d p q r : Finset α}

theorem three_answer (l : ChoiceLaw S A) (small : S.card ≤ 4)
    (u : a ∈ S) (v : b ∈ S.erase a) (w : c ∈ S.erase a) (bc : b ≠ c)
    (two : ∀ i ∈ S.erase a, Two (A i))
    (ap : A a p) (bq : A b q) (cr : A c r) (pq : Touch p q) (pr : Touch p r) :
    Answer S A := by
  obtain ⟨q',bq',nq⟩ := (two b v).another q
  obtain ⟨r',cr',nr⟩ := (two c w).another r
  have ab := Ne.symm (mem_erase.mp v).1
  have ac := Ne.symm (mem_erase.mp w).1
  have vb := mem_of_mem_erase v
  have wc := mem_of_mem_erase w
  have fp : ¬Touch p q' := fun t => nq (l.single _ u _ vb ab _ ap _ _ bq' bq t pq)
  have gp : ¬Touch p r' := fun t => nr (l.single _ u _ wc ac _ ap _ _ cr' cr t pr)
  obtain ⟨qr,unique⟩ := l.double _ u _ vb _ wc ab ac bc _ _ _ _ _ ap bq cr bq' cr' pq pr nq nr
  apply Answer.extend (p:=p) _ ap
  apply Answer.extend (p:=q') _ (show avoid A p b q' from ⟨bq',fp⟩)
  apply Answer.extend (p:=r') _ (show avoid (avoid A p) q' c r' from ⟨⟨cr',gp⟩,qr⟩)
  have cw : c ∈ (S.erase a).erase b := mem_erase.mpr ⟨Ne.symm bc,w⟩
  apply single_answer
  · rw [card_erase_of_mem cw,card_erase_of_mem v,card_erase_of_mem u]
    omega
  intro d hd
  obtain ⟨dc,hd'⟩ := mem_erase.mp hd
  obtain ⟨db,hd''⟩ := mem_erase.mp hd'
  obtain ⟨da,k⟩ := mem_erase.mp hd''
  have cross := unique d k (Ne.symm da) (Ne.symm db) (Ne.symm dc)
  have one : ∀ s s', A d s → A d s' → (Touch q' s ∨ Touch r' s) →
      (Touch q' s' ∨ Touch r' s') → s = s' := by
    intro s s' hs hs' j j'
    rcases j with h|h <;> rcases j' with h'|h'
    · exact l.single _ vb _ k (Ne.symm db) _ bq' _ _ hs hs' h h'
    · exact cross _ _ hs hs' h h'
    · exact (cross _ _ hs' hs h' h).symm
    exact l.single _ wc _ k (Ne.symm dc) _ cr' _ _ hs hs' h h'
  obtain ⟨s,hs,n⟩ := escape (R:=fun s => Touch q' s ∨ Touch r' s) (two d hd'') one

  have pn := l.none _ u _ vb _ wc _ k ab ac (Ne.symm da) bc (Ne.symm db) (Ne.symm dc)
    _ _ _ _ ap bq cr hs pq pr
  exact ⟨s,⟨⟨hs,pn⟩,fun h => n (.inl h)⟩,fun h => n (.inr h)⟩

theorem choose_menus (l : ChoiceLaw S A) (small : S.card ≤ 4)
    (ex : ∀ i ∈ S, ∃ p, A i p) (few : AtMostOne S A) : Answer S A := by
  classical
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    by_cases low : S.card ≤ 1
    · exact single_answer low ex
    have first : ∃ a ∈ S, ∀ b ∈ S.erase a, Two (A b) := by
      by_cases only : ∃ a ∈ S, ¬Two (A a)
      · obtain ⟨a,u,e⟩ := only
        exact ⟨a,u,fun b v => Classical.byContradiction fun n =>
          (mem_erase.mp v).1 (few b (mem_of_mem_erase v) a u n e)⟩
      push Not at only
      obtain ⟨a,u⟩ := card_pos.mp (show 0 < S.card by omega)
      exact ⟨a,u,fun b v => only b (mem_of_mem_erase v)⟩
    obtain ⟨a,u,two⟩ := first
    obtain ⟨p,ap⟩ := ex a u
    by_cases ok : AtMostOne (S.erase a) (avoid A p)
    · apply Answer.extend (p:=p) _ ap
      have ss : S.erase a ⊂ S := erase_ssubset u
      apply ih _ ss (l.sub ss.1 (fun _ _ h => h.1)) ((card_le_card ss.1).trans small) _ ok
      intro b v
      exact escape (R:=Touch p) (two b v)
        (l.single _ u _ (mem_of_mem_erase v) (Ne.symm (mem_erase.mp v).1) _ ap)
    have one : ∀ b ∈ S.erase a, ¬Two (avoid A p b) → ∃ q, A b q ∧ Touch p q := by
      intro b v none
      by_contra! h
      obtain ⟨x,y,xm,ym,n⟩ := two b v
      exact none ⟨x,y,⟨xm,h _ xm⟩,⟨ym,h _ ym⟩,n⟩
    unfold AtMostOne at ok
    push Not at ok
    obtain ⟨b,v,c,w,nb,nc,diff⟩ := ok
    obtain ⟨q,bq,pq⟩ := one _ v nb
    obtain ⟨r,cr,pr⟩ := one _ w nc
    exact three_answer l small u v w diff two ap bq cr pq pr

theorem including_quiet (l : ChoiceLaw S A) (small : S.card ≤ 4)
    (ex : ∀ i ∈ S, Two (A i) ∨ ∃ p, A i p ∧ Quiet S A i p) :
    Answer S A := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases all : ∀ i ∈ S, Two (A i)
    · apply choose_menus l small
      · intro i u
        obtain ⟨x,_,a,_⟩ := all i u
        exact ⟨x,a⟩
      exact fun _ u _ _ h => (h (all _ u)).elim
    push Not at all
    obtain ⟨i,u,one⟩ := all
    obtain ⟨p,h,q⟩ := (ex i u).resolve_left one
    have ss : S.erase i ⊂ S := erase_ssubset u
    obtain ⟨f,g,c⟩ := ih _ ss (l.sub ss.1 (fun _ _ z => z)) ((card_le_card ss.1).trans small)
      (by
        intro j v
        rcases ex j (ss.1 v) with e|⟨x,y,z⟩
        · exact .inl e
        exact .inr ⟨x,y,fun b t => z b (ss.1 t)⟩)
    exact Answer.extend (a:=i) ⟨f,fun b v => ⟨g b v,
      q b (ss.1 v) (Ne.symm (mem_erase.mp v).1) _ (g b v)⟩,c⟩ h

end Sauer.Links
