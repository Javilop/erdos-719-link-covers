import Buy

/- Supplement, Section 6. One prescribed row may have just one option. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

theorem one_loose {S : Family α} {A : Menu α} (l : ChoiceLaw S A) (small : S.card ≤ 4)
    (x : Finset α) (ex : ∀ i ∈ S, Two (A i) ∨ ∃ p, A i p ∧ (i = x ∨ Quiet S A i p)) :
    Answer S A := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases all : ∀ i ∈ S, i ≠ x → Two (A i)
    · apply choose_menus l small
      · intro i u
        rcases ex i u with ⟨p,_,a,_⟩|⟨p,a,_⟩ <;> exact ⟨p,a⟩
      intro i u j v a b
      exact (not_ne_iff.mp (fun h => a (all i u h))).trans
        (not_ne_iff.mp (fun h => b (all j v h))).symm
    push Not at all
    obtain ⟨i,u,ne,one⟩ := all
    obtain ⟨p,h,q⟩ := (ex i u).resolve_left one
    have quiet := q.resolve_left ne
    have ss : S.erase i ⊂ S := erase_ssubset u
    obtain ⟨f,g,c⟩ := ih _ ss (l.sub ss.1 (fun _ _ z => z)) ((card_le_card ss.1).trans small)
      (by
        intro j v
        rcases ex j (ss.1 v) with e|⟨w,y,z⟩
        · exact .inl e
        exact .inr ⟨w,y,z.imp_right (fun k b t => k b (ss.1 t))⟩)
    exact Answer.extend (a:=i) ⟨f,fun b v => ⟨g b v,
      quiet b (ss.1 v) (Ne.symm (mem_erase.mp v).1) _ (g b v)⟩,c⟩ h

theorem single_payment [Inhabited α] (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M)
    (p : Private M F U P) :
    ∃ D : Family α, Uniform 3 D ∧ D.card ≤ 3 ∧ Pays D U ∧
        ∀ T, Place F M T → U ∈ contacts M T → ¬Pays D T → optionsFor F M T U P := by
  obtain ⟨a,ma,ap,_⟩ := private_swap m sz u p
  have au := mark_sub ma
  obtain ⟨v,f⟩ := private_form m sz u p au ap
  obtain ⟨b,bm⟩ := card_pos.mp
    (show 0 < (U.erase a).card by rw [card_erase_of_mem au,sz _ (m.1 u)];decide)
  obtain ⟨diff',bu⟩ := mem_erase.mp bm
  have diff := Ne.symm diff'
  have av : a ≠ v := fun h => f.notU (h ▸ au)
  have bv : b ≠ v := fun h => f.notU (h ▸ bu)
  let D : Family α := {U.erase a,U.erase b,{a,b,v}}
  have da : U.erase a ∈ D := by simp [D]
  have db : U.erase b ∈ D := by simp [D]
  have dv : ({a,b,v} : Finset α) ∈ D := by simp [D]
  refine ⟨D,?_,?_,⟨_,da,erase_subset _ _⟩,?_⟩
  · intro E e
    simp only [D,mem_insert,mem_singleton] at e
    rcases e with rfl|rfl|rfl
    · rw [card_erase_of_mem au,sz _ (m.1 u)]
    · rw [card_erase_of_mem bu,sz _ (m.1 u)]
    simp [diff,av,bv]
  · have l := card_insert_le (U.erase a) ({U.erase b,{a,b,v}} : Family α)
    have j := card_insert_le (U.erase b) ({{a,b,v}} : Family α)
    rw [card_singleton] at j
    unfold D
    omega
  intro T z r no
  have h := (z.row r).rev
  have na : namePt U T ≠ a := by
    intro eq
    exact no ⟨_,da,h.hit.side au (eq ▸ h.notP)⟩
  have nb : namePt U T ≠ b := by
    intro eq
    exact no ⟨_,db,h.hit.side bu (eq ▸ h.notP)⟩
  have nv : namePt T U ≠ v := by
    intro eq
    apply no
    exact ⟨_,dv,insert_subset (h.hit.keep h.fromU h.notP au (Ne.symm na))
      (insert_subset (h.hit.keep h.fromU h.notP bu (Ne.symm nb))
      (singleton_subset_iff.mpr (eq ▸ h.intoP)))⟩
  exact ⟨p,fun j => (h.share f j).elim na nv⟩

theorem single_bonus (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M)
    (one : (alts F M U).card = 1) :
    tau 3 F + 3*books F M + others F M + 1 ≤ 4*M.card := by
  classical
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < U.card by rw [sz _ (m.1 u)];decide)
  let : Inhabited α := ⟨x⟩
  let charge := fun T => 3*book F M T + several F M T + if T = U then 1 else 0
  have e : ∀ B ∈ M, ∃ D : Family α, Uniform 3 D ∧
      D.card ≤ 4-charge B ∧ Pays D B ∧
      ∀ T, Place F M T → B ∈ contacts M T → ¬Pays D T →
        Two (optionsFor F M T B) ∨ ∃ P, optionsFor F M T B P ∧
          (B = U ∨ Quiet (contacts M T) (optionsFor F M T) B P) := by
    intro B h
    by_cases same : B = U
    · subst B
      obtain ⟨P,p⟩ := card_pos.mp (show 0 < (alts F M U).card by omega)
      obtain ⟨D,d,c,q,g⟩ := single_payment m sz u (is_alt.mp p)
      exact ⟨D,d,by simpa [charge,book,several,one] using c,q,
        fun T z h n => Or.inr ⟨P,g T z h n,Or.inl rfl⟩⟩
    obtain ⟨D,d,c,q,g⟩ := row_price m sz h
    refine ⟨D,d,by simpa [charge,same] using c,q,?_⟩
    intro T z j n
    rcases g T z j n with a|⟨P,p,r⟩
    · exact .inl a
    exact .inr ⟨P,p,.inr r⟩
  choose! K kh ks kr ko using e
  let C := M.biUnion K
  have sub : ∀ B ∈ M, K B ⊆ C := fun _ h => subset_biUnion_of_mem K h
  have ct : tau 3 F ≤ ∑ B ∈ M, (K B).card := by
    apply tau_le
    refine ⟨C,?_,?_,card_biUnion_le⟩
    · intro E x
      obtain ⟨B,h,k⟩ := mem_biUnion.mp x
      exact kh _ h _ k
    intro T t
    by_contra fail
    have n : T ∉ M := fun y => fail ((kr _ y).mono (sub _ y))
    have z : Place F M T := ⟨m,sz,t,n⟩
    apply z.impossible
    apply one_loose z.law z.four U
    intro B h
    have c := (in_contact.mp h).1
    exact ko _ c T z h (fun k => fail (k.mono (sub _ c)))
  have l : ∀ B ∈ M, (K B).card + charge B ≤ 4 := by
    intro B h
    have bound : charge B ≤ 4 := by
      have hB : 3*book F M B + several F M B ≤ 3 := by
        by_cases q : book F M B = 0
        · unfold several
          split <;> omega
        have val : book F M B = 1 := by unfold book at q ⊢; split_ifs at q ⊢ <;> omega
        simp [several,val]
      unfold charge
      split <;> omega
    have := ks _ h
    omega
  have t := sum_le_sum l
  have g : (∑ B ∈ M, charge B) = 3*books F M + others F M + 1 := by
    simp [charge,sum_add_distrib,←mul_sum,books,others,u]
  rw [sum_add_distrib,g,sum_const,smul_eq_mul] at t
  omega

end Sauer.Links
