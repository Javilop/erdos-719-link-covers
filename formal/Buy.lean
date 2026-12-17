import TwoBooks
import Pin

/- Lemma 6 and the four-set bound through packing number fourteen. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

theorem buy_two [Inhabited α] (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M)
    (few : (marks M F U).card ≤ 1) (many : 2 ≤ (alts F M U).card) : Buys F M U 3 := by
  obtain ⟨P,p,Q,q,n⟩ := one_lt_card.mp many
  have y := is_alt.mp p
  have w := is_alt.mp q
  obtain ⟨a,ma,ap,_⟩ := private_swap m sz u y
  obtain ⟨b,mb,bq,_⟩ := private_swap m sz u w
  have aeq := card_le_one.mp few b mb a ma
  subst b
  have au := mark_sub ma
  obtain ⟨e,pe⟩ := private_form m sz u y au ap
  obtain ⟨f,qf⟩ := private_form m sz u w au bq
  have ef : e ≠ f := fun t => n (pe.equal qf rfl t)
  obtain ⟨h,s⟩ := select m sz u au pe.notU qf.notU ef
  let D := (U.erase h).image (erase U)
  have pay : U.erase a ∈ D := mem_image_of_mem (erase U) (mem_erase.mpr ⟨Ne.symm s.2.1,au⟩)
  refine ⟨D,?_,?_,⟨_,pay,erase_subset _ _⟩,?_⟩
  · intro E x
    obtain ⟨d,k,rfl⟩ := mem_image.mp x
    rw [card_erase_of_mem (mem_of_mem_erase k),sz _ (m.1 u)]
  · exact card_image_le.trans (by rw [card_erase_of_mem s.1,sz _ (m.1 u)])
  intro T z j no
  have g := (z.row j).rev
  have drop : namePt U T = h := by
    by_contra x
    exact no ⟨_,mem_image_of_mem (erase U) (mem_erase.mpr ⟨x,g.fromU⟩),
      g.hit.side g.fromU g.notP⟩
  have na := show namePt U T ≠ a from drop.symm ▸ s.2.1
  by_cases a1 : namePt T U = e
  · exact .inr ⟨Q,alone z j y w pe qf s ef drop a1⟩
  by_cases a2 : namePt T U = f
  · exact .inr ⟨P,alone z j w y qf pe s.rev (Ne.symm ef) drop a2⟩
  exact .inl ⟨P,Q,⟨y,fun t => (g.share pe t).elim na a1⟩,
    ⟨w,fun t => (g.share qf t).elim na a2⟩,n⟩

theorem row_price (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M) :
    Buys F M U (4-(3*book F M U + several F M U)) := by
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < U.card by rw [sz _ (m.1 u)];decide)
  let : Inhabited α := ⟨x⟩
  by_cases l : 2 ≤ (alts F M U).card
  · by_cases s : (marks M F U).card ≤ 1
    · by_cases g : 3 ≤ (alts F M U).card
      · simpa [several,book,l,s,g] using buy_spine m sz u s g
      simpa [several,book,l,s,g] using buy_two m sz u s l
    simpa [several,book,l,s] using buy_top m sz u (by omega)
  simpa [several,book,l,show ¬ 3 ≤ (alts F M U).card by omega] using buy_four m sz u

theorem lemma_six (F M : Family α) (sz : Uniform 4 F) (m : MaximalSize F M) : Economy F M := by
  classical
  have e : ∀ U ∈ M, ∃ D : Family α, Uniform 3 D ∧
      D.card ≤ 4-(3*book F M U + several F M U) ∧ Pays D U ∧
      ∀ T, Place F M T → U ∈ contacts M T → ¬Pays D T → Safe F M T U :=
    fun U u => row_price m sz u
  choose! K kh ks kr ko using e
  let C := M.biUnion K
  have sub : ∀ U ∈ M, K U ⊆ C := fun _ h => subset_biUnion_of_mem K h
  have ct : tau 3 F ≤ ∑ U ∈ M, (K U).card := by
    apply tau_le
    refine ⟨C,?_,?_,card_biUnion_le⟩
    · intro E x
      obtain ⟨U,u,p⟩ := mem_biUnion.mp x
      exact kh _ u _ p
    intro T t
    by_contra fail
    have n : T ∉ M := fun y => fail ((kr _ y).mono (sub _ y))
    have z : Place F M T := ⟨m,sz,t,n⟩
    apply z.augment
    intro U u
    have c := (in_contact.mp u).1
    exact ko _ c T z u (fun k => fail (k.mono (sub _ c)))
  have l : ∀ U ∈ M, (K U).card + 3*book F M U + several F M U ≤ 4 := by
    intro U u
    have bound : 3*book F M U + several F M U ≤ 4 := by
      unfold several book
      split_ifs <;> decide
    have := ks _ u
    omega
  have t := sum_le_sum l
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at t
  unfold Economy books others
  omega

theorem through_fourteen (low : LowTriples α) (ten : WeakTriples α 10) :
    FourBound α 14 := using_economy low ten lemma_six

end Sauer.Links
