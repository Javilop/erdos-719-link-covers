import Augment
import Alternatives

/- The top case and the case with at least three alternatives through the same triple. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

def Safe (F M : Family α) (T U : Finset α) :=
  Two (optionsFor F M T U) ∨ ∃ P, optionsFor F M T U P ∧
    Quiet (contacts M T) (optionsFor F M T) U P

def Buys (F M : Family α) (U : Finset α) (b : ℕ) :=
  ∃ D : Family α, Uniform 3 D ∧ D.card ≤ b ∧ Pays D U ∧
    ∀ T, Place F M T → U ∈ contacts M T → ¬Pays D T → Safe F M T U

theorem private_form {a : α} (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M)
    (p : Private M F U P) (au : a ∈ U) (out : a ∉ P) : ∃ v, Move U P a v := by
  obtain ⟨_,_,_,x,xp,xu,_⟩ := private_swap m sz u p
  exact ⟨x,p.hit,au,out,xp,xu⟩

theorem buy_four (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M) : Buys F M U 4 := by
  have t := sz U (m.1 u)
  exact ⟨faces U,face_card t,card_image_le.trans t.le,face_buys (r:=3) t (self_touch _),
    fun _ _ h n => (n (face_buys (r:=3) t (in_contact.mp h).2)).elim⟩

variable [Inhabited α]

theorem buy_top (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M)
    (many : 2 ≤ (marks M F U).card) : Buys F M U 3 := by
  obtain ⟨a,ma,b,mb,diff⟩ := one_lt_card.mp many
  obtain ⟨au,P,p,ap⟩ := marked.mp ma
  obtain ⟨bu,Q,q,bq⟩ := marked.mp mb
  obtain ⟨v,f⟩ := private_form m sz u p au ap
  obtain ⟨w,g⟩ := private_form m sz u q bu bq
  have same := (f.share g (p.meet m u q)).resolve_left diff
  subst w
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
  refine Or.inl ⟨P,Q,⟨p,fun j => (h.share f j).elim na nv⟩,
    ⟨q,fun j => (h.share g j).elim nb nv⟩,?_⟩
  intro e
  subst Q
  exact diff (f.hit.unique au ap bu bq)

theorem buy_spine (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M)
    (few : (marks M F U).card ≤ 1) (many : 3 ≤ (alts F M U).card) : Buys F M U 1 := by
  obtain ⟨P,p⟩ := card_pos.mp (show 0 < (alts F M U).card by omega)
  obtain ⟨a,ma,_,_⟩ := private_swap m sz u (is_alt.mp p)
  have au := mark_sub ma
  refine ⟨{U.erase a},?_,by simp,⟨_,mem_singleton_self _,erase_subset _ _⟩,?_⟩
  · intro E e
    rw [mem_singleton.mp e,card_erase_of_mem au,sz _ (m.1 u)]
  intro T z r no
  have h := (z.row r).rev
  have na : namePt U T ≠ a := fun e => no ⟨_,mem_singleton_self _,h.hit.side au (e ▸ h.notP)⟩
  let R := insert (namePt T U) (U.erase a)
  have ok : ∀ Q ∈ (alts F M U).erase R, optionsFor F M T U Q := by
    intro Q q
    obtain ⟨out,b⟩ := mem_erase.mp q
    have d := is_alt.mp b
    have aq : a ∉ Q := by
      obtain ⟨x,mx,n,_⟩ := private_swap m sz u d
      rwa [←card_le_one.mp few x mx a ma]
    obtain ⟨w,g⟩ := private_form m sz u d au aq
    refine ⟨d,fun j => out ?_⟩
    rw [g.expand,←(h.share g j).resolve_left na]
  obtain ⟨Q,q,B,b,n⟩ := one_lt_card.mp
    (show 1 < ((alts F M U).erase R).card by
      by_cases t : R ∈ alts F M U
      · rw [card_erase_of_mem t];omega
      rw [erase_eq_of_notMem t];omega)
  exact .inl ⟨Q,B,ok _ q,ok _ b,n⟩

end Sauer.Links
