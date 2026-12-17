import RowCovers

/- The forced survivor for two alternatives sharing a triple is isolated. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

variable {V : Finset α} {a e f h : α}

def Selected (M : Family α) (U : Finset α) (a e f h : α) : Prop :=
  h ∈ U ∧ h ≠ a ∧ ∀ V ∈ M, a ∈ V → e ∈ V → f ∈ V → (∃ x ∈ U, x ≠ a ∧ x ∈ V) → h ∈ V

omit [LinearOrder α] in
theorem Selected.rev (s : Selected M U a e f h) : Selected M U a f e h :=
  ⟨s.1,s.2.1,fun V v u z w => s.2.2 V v u w z⟩

theorem select (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M)
    (au : a ∈ U) (eu : e ∉ U) (fu : f ∉ U) (ef : e ≠ f) : ∃ h, Selected M U a e f h := by
  have ae : a ≠ e := fun g => eu (g ▸ au)
  have af : a ≠ f := fun g => fu (g ▸ au)
  have count : ({a,e,f} : Finset α).card + 1 = 4 := by simp [ae,af,ef]
  by_cases ex : ∃ W ∈ M, a ∈ W ∧ e ∈ W ∧ f ∈ W ∧ ∃ x ∈ U, x ≠ a ∧ x ∈ W
  · obtain ⟨W,w,aw,ew,fw,x,xu,xa,xw⟩ := ex
    refine ⟨x,xu,xa,?_⟩
    intro V v av ev fv _
    have ct := touching_face (A:=V) (B:=W) (C:={a,e,f})
      (by rw [sz _ (m.1 v),sz _ (m.1 w)]) (by rw [sz _ (m.1 v),count])
      (insert_subset av (insert_subset ev (singleton_subset_iff.mpr fv)))
      (insert_subset aw (insert_subset ew (singleton_subset_iff.mpr fw)))
    exact (m.2.1 _ w _ v ct.symm) ▸ xw
  obtain ⟨x,y⟩ := card_pos.mp (show 0 < (U.erase a).card by rw [card_erase_of_mem au,sz _ (m.1 u)];decide)
  exact ⟨x,(mem_erase.mp y).2,(mem_erase.mp y).1,fun V v b c d t => (ex ⟨V,v,b,c,d,t⟩).elim⟩

variable [Inhabited α]

theorem alone (z : Place F M T) (u : U ∈ contacts M T)
    (p : Private M F U P) (q : Private M F U Q)
    (pe : Move U P a e) (qf : Move U Q a f) (s : Selected M U a e f h)
    (ef : e ≠ f) (drop : namePt U T = h) (tip : namePt T U = e) :
    optionsFor F M T U Q ∧ Quiet (contacts M T) (optionsFor F M T) U Q := by
  have r := (z.row u).rev
  have nah : namePt U T ≠ a := drop.symm ▸ s.2.1
  have o : optionsFor F M T U Q :=
    ⟨q,fun d => (r.share qf d).elim nah (fun j => ef (tip.symm.trans j))⟩
  have yh : namePt U Q = a := qf.hit.unique
    (z.shape u o).alt.fromU (z.shape u o).alt.notP pe.fromU qf.notP
  have vf : namePt Q U = f := qf.hit.symm.unique
    (z.shape u o).alt.intoP (z.shape u o).alt.notU qf.intoP qf.notU
  have atT : a ∈ T := r.hit.keep r.fromU r.notP pe.fromU (Ne.symm nah)
  have eT : e ∈ T := tip ▸ r.intoP
  refine ⟨o,?_⟩
  intro V v n B b t
  have W := z.row v
  have av : namePt T V ≠ a := by
    intro d
    have common : Touch V P := by
      have m : Move T P a h := by
        have hP : h ∈ P := pe.hit.keep pe.fromU pe.notP s.1 s.2.1
        have tp : Touch T P := r.agree pe (.inr tip)
        exact ⟨tp,atT,pe.notP,hP,drop ▸ r.notP⟩
      exact W.agree m (.inl d)
    exact n (p.only V (in_contact.mp v).1 common).symm
  rcases z.conflict u v n o b t with which|which
  · exact av (which.2.1.symm.trans yh)
  have fv : namePt V T = f := which.2.1.symm.trans vf
  have ev : namePt T V ≠ e := fun d => (z.names u v n).1 (tip.trans d.symm)
  have bound : 0 < (((U.erase a).erase h).erase (namePt T V)).card := by
    have cu : ((U.erase a).erase h).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨s.2.1,s.1⟩),card_erase_of_mem pe.fromU,
        z.sz _ (z.m.1 (in_contact.mp u).1)]
    by_cases c : namePt T V ∈ (U.erase a).erase h
    · rw [card_erase_of_mem c,cu];decide
    rw [erase_eq_of_notMem c,cu];decide
  obtain ⟨x,hx⟩ := card_pos.mp bound
  obtain ⟨out,i⟩ := mem_erase.mp hx
  obtain ⟨xh,j⟩ := mem_erase.mp i
  obtain ⟨xa,xu⟩ := mem_erase.mp j
  have xv := W.hit.keep W.fromU W.notP (r.hit.keep r.fromU r.notP xu
    (fun g => xh (g.trans drop))) out
  have hv := s.2.2 V (in_contact.mp v).1 (W.hit.keep W.fromU W.notP atT (Ne.symm av))
    (W.hit.keep W.fromU W.notP eT (Ne.symm ev)) (fv ▸ W.intoP) ⟨x,xu,xa,xv⟩
  have hv' : namePt U T = namePt V T :=
    W.hit.symm.unique (drop.symm ▸ hv) r.notP W.intoP W.notU
  exact (z.names u v n).2 hv'

end Sauer.Links
