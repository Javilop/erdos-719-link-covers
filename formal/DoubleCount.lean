import Alternatives

/- Double count the degrees and the private arrivals. The top case uses only two pairs. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

theorem link_count (X : Finset α) (H : Family α) :
    (∑ v ∈ X, (Link v H).card) = ∑ P ∈ H, (X.filter fun v => v ∈ P).card := by
  have ct : ∀ v, (Link v H).card = (H.filter fun P => v ∈ P).card := by
    intro v
    unfold Link
    apply card_image_of_injOn
    intro U u V w eq
    exact (insert_erase (mem_filter.mp u).2).symm.trans
      ((congrArg (insert v) eq).trans (insert_erase (mem_filter.mp w).2))
  calc
    _ = ∑ v ∈ X, ∑ P ∈ H, if v ∈ P then 1 else 0 := by simp [ct]
    _ = ∑ P ∈ H, ∑ v ∈ X, if v ∈ P then 1 else 0 := sum_comm
    _ = _ := by simp only [sum_boole,Nat.cast_id]

theorem degree_sum (m : MaximalSize F M) (sz : Uniform 4 F) :
    (∑ v ∈ pts F, (Link v M).card) = 4*M.card := by
  rw [link_count]
  calc
    _ = ∑ _P ∈ M, 4 := by
      apply sum_congr rfl
      intro P p
      have sub : P ⊆ pts F := fun _ h => point_iff.mpr ⟨_,m.1 p,h⟩
      have same : ((pts F).filter fun v => v ∈ P) = P :=
        Finset.ext fun x => mem_filter.trans ⟨And.right,fun a => ⟨sub a,a⟩⟩
      rw [same,sz _ (m.1 p)]
    _ = _ := by simp [Nat.mul_comm]

theorem block_count (F M : Family α) (U : Finset α) :
    (∑ v ∈ pts F, (block v F M U).card) ≤ (alts F M U).card := by
  calc
    _ = ∑ v ∈ pts F \ U, (Link v (alts F M U)).card := by
      rw [show pts F \ U = (pts F).filter (fun v => v ∉ U) by ext; simp, sum_filter]
      apply sum_congr rfl
      intro v _
      by_cases h : v ∈ U <;> simp [block,h]
    _ ≤ _ := by
      rw [link_count]
      calc
        _ ≤ ∑ _P ∈ alts F M U, 1 := by
          apply sum_le_sum
          intro P p
          have j := is_alt.mp p
          apply card_le_one.mpr
          intro x hx y hy
          obtain ⟨i,xp⟩ := mem_filter.mp hx
          obtain ⟨l,yp⟩ := mem_filter.mp hy
          exact j.hit.symm.unique xp (mem_sdiff.mp i).2 yp (mem_sdiff.mp l).2
        _ = _ := by simp

omit [LinearOrder α] in
theorem tau_nil (r : ℕ) : tau r (∅ : Family α) = 0 := by
  exact Nat.eq_zero_of_le_zero (tau_le ⟨∅,by simp [Uniform],by simp [Covers],by simp⟩)

theorem tau_card (sz : Uniform (r+1) F) : tau r F ≤ F.card := by
  obtain ⟨M,m⟩ := pack_exists F
  have l := greedy sz
  rw [max_nup m] at l
  have := card_le_card m.1
  omega

theorem top_cost (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M)
    (large : 2 ≤ (marks M F U).card) :
    (∑ v ∈ pts F, tau 2 (block v F M U)) ≤ 2 := by
  obtain ⟨x,xt,xu,top⟩ := top_point m sz u large
  rw [sum_eq_single_of_mem x xt]
  · have t : ∀ P ∈ block x F M U, ∀ Q ∈ block x F M U, Touch P Q := by
      intro P hp Q hq
      obtain ⟨_,a,p⟩ := in_block.mp hp
      obtain ⟨_,b,q⟩ := in_block.mp hq
      exact lower_touch (p.meet m u q) a b
    obtain ⟨C,c,d,l⟩ := pair_cover (r:=2) (block_size sz) t
    have le := single_le_sum (f:=fun v => (block v F M U).card) (fun _ _ => Nat.zero_le _) xt
    have b := le.trans ((block_count F M U).trans (top_count m sz u large))
    exact tau_le ⟨C,c,d,by omega⟩
  intro v _ ne
  have emp : block v F M U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro P p
    obtain ⟨out,_,alt⟩ := in_block.mp p
    exact ne (alt.hit.symm.unique (mem_insert_self _ _) out (top _ alt)
      xu)
  rw [emp,tau_nil]

theorem row_sums (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M) :
    (∑ v ∈ pts F, tau 2 (block v F M U)) ≤ 1+((pts F).card-5)*book F M U + several F M U ∧
    (∑ v ∈ pts F, (block v F M U).card) ≤ 1+((pts F).card-5)*book F M U + 3*several F M U := by
  have cost : (∑ v ∈ pts F, tau 2 (block v F M U)) ≤ (alts F M U).card :=
    le_trans (sum_le_sum fun _ _ => tau_card (block_size sz)) (block_count F M U)
  have size := block_count F M U
  by_cases a : (alts F M U).card ≤ 1
  · simp [several,book,show ¬ 2 ≤ (alts F M U).card by omega,
      show ¬ 3 ≤ (alts F M U).card by omega]
    omega
  by_cases z : (marks M F U).card ≤ 1
  · have l := spine_inj m sz u z
    by_cases g : 3 ≤ (alts F M U).card
    · simp [several,book,z,g]; omega
    · simp [several,book,z,g,show 2 ≤ (alts F M U).card by omega]; omega
  have c := top_cost m sz u (by omega)
  have d := top_count m sz u (by omega)
  simp [several,book,z,show 2 ≤ (alts F M U).card by omega]
  omega

end Sauer.Links
