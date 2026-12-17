import Nine
import Mathlib.Data.Fintype.Perm

/- Average the intersection with any packing over all point permutations. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]


variable [Fintype α] {F H D : Family α} {U V : Finset α} {k m : ℕ}

theorem set_perm (eq : U.card = V.card) : ∃ e : Equiv.Perm α, U.image e = V := by
  let p := fun x => x ∈ U
  let q := fun x => x ∈ V
  have cnt : Fintype.card {x // p x} = Fintype.card {x // q x} := by
    simpa [p,q] using eq
  let f := Fintype.equivOfCardEq cnt
  have cnt' : Fintype.card {x // ¬p x} = Fintype.card {x // ¬q x} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,cnt]
  let g := Fintype.equivOfCardEq cnt'
  let a := Equiv.sumCompl p
  let e := a.symm.trans ((Equiv.sumCongr f g).trans (Equiv.sumCompl q))
  refine ⟨e,eq_of_subset_of_card_le ?_ ?_⟩
  · intro y h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    let z : {x // p x} ⊕ {x // ¬p x} := Sum.inl ⟨x,hx⟩
    have hz : a z = x := rfl
    have he : a.symm x = z := a.symm_apply_eq.mpr hz.symm
    change (Equiv.sumCompl q) ((Equiv.sumCongr f g) (a.symm x)) ∈ V
    rw [he]
    exact (f ⟨x,hx⟩).property
  · rw [card_image_of_injective _ e.injective,eq]

def rotate (e : Equiv.Perm α) : Equiv.Perm (Equiv.Perm α) where
  toFun x := x.trans e
  invFun x := x.trans e.symm
  left_inv x := by ext; simp
  right_inv x := by ext; simp

def hits (D : Family α) (U : Finset α) : ℕ :=
  ∑ e : Equiv.Perm α, if U ∈ ren e D then 1 else 0

theorem hits_eq (D : Family α) (eq : U.card = V.card) : hits D U = hits D V := by
  obtain ⟨e,rfl⟩ := set_perm eq
  apply Fintype.sum_equiv (rotate e)
  intro x
  have sub : Good e univ := e.injective.injOn
  have hh : U.image e ∈ ren (rotate e x) D ↔ U ∈ ren x D := by
    simp only [ren, mem_image]
    constructor
    · rintro ⟨Y,y,s⟩
      refine ⟨Y,y,?_⟩
      apply sub.row_eq (subset_univ _) (subset_univ _)
      rw [image_image]
      exact s
    · rintro ⟨Y,y,rfl⟩
      exact ⟨Y,y,by rw [image_image]; rfl⟩
  simp only [hh]

theorem total_hits (D : Family α) (sz : Uniform k F) (e : U.card = k) :
    (∑ p : Equiv.Perm α, (F ∩ ren p D).card) = F.card * hits D U := by
  have split : ∀ p : Equiv.Perm α,
      (F ∩ ren p D).card = ∑ Y ∈ F, if Y ∈ ren p D then 1 else 0 := by
    intro p
    rw [sum_boole,filter_mem_eq_inter,Nat.cast_id]
  simp_rw [split]
  rw [sum_comm]
  calc
    _ = ∑ _Y ∈ F, hits D U := sum_congr rfl fun Y y => hits_eq D ((sz _ y).trans e.symm)
    _ = _ := by simp

theorem average_pack (sz : Uniform k F) (lim : Limited m F) (ud : Uniform k D)
    (pk : Packed D) (ne : D.Nonempty) :
    F.card*D.card ≤ (Fintype.card α).choose k * m := by
  obtain ⟨U,u⟩ := ne
  let A := univ.powersetCard k (α:=α)
  let t := Fintype.card (Equiv.Perm α)
  let c := hits D U
  have ass : Inside univ D := fun _ _ => subset_univ _
  have bound : F.card * c ≤ t*m := by
    rw [show c = hits D U from rfl,← total_hits D sz (ud _ u)]
    calc
      _ ≤ ∑ _p : Equiv.Perm α, m := by
        apply sum_le_sum
        intro p _
        have good : Good p univ := p.injective.injOn
        have r := good.pack ass pk
        apply lim _ inter_subset_left
        exact fun _ a _ b => r _ (mem_inter.mp a).2 _ (mem_inter.mp b).2
      _ = _ := by simp [t]
  have same : t * D.card = (Fintype.card α).choose k * c := by
    have sa : Uniform k A := fun _ y => (mem_powersetCard.mp y).2
    have ra : A.card = (Fintype.card α).choose k := by simp [A,card_powersetCard]
    rw [←ra,show c = hits D U from rfl,← total_hits D sa (ud _ u)]
    symm
    calc
      _ = ∑ _p : Equiv.Perm α, D.card := by
        refine sum_congr rfl ?_
        intro p _
        have good : Good p univ := p.injective.injOn
        have inc : ren p D ⊆ A :=
          fun _ y => mem_powersetCard.mpr ⟨subset_univ _,good.uniform ass ud _ y⟩
        rw [inter_eq_right.mpr inc,good.row_count ass]
      _ = _ := by simp [t]
  have pos : 0 < t := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    t * (F.card*D.card) = F.card * (t*D.card) := by ring
    _ = (Fintype.card α).choose k * (F.card*c) := by rw [same]; ring
    _ ≤ (Fintype.card α).choose k * (t*m) := Nat.mul_le_mul_left _ bound
    _ = _ := by ring


end Sauer.Links
