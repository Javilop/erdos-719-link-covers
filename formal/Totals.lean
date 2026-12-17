import DoubleCount

/- The two sums in Section 12. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

theorem gather {β : Type*} (X : Finset β) (part : β → Family α)
    (u : ∀ i ∈ X, Uniform (r+1) (part i)) (all : ∀ P ∈ H, ∃ i ∈ X, P ∈ part i) :
    tau r H ≤ ∑ i ∈ X, tau r (part i) ∧ H.card ≤ ∑ i ∈ X, (part i).card := by
  classical
  have ex : ∀ i ∈ X, ∃ C : Family α,
      Uniform r C ∧ Covers (part i) C ∧ C.card ≤ tau r (part i) :=
    fun i a => tau_witness (u i a)
  choose! C c d l using ex
  refine ⟨tau_le ⟨X.biUnion C,?_,?_,card_biUnion_le.trans (sum_le_sum l)⟩,
    le_trans (card_le_card ?_) (card_biUnion_le (s:=X) (t:=part))⟩
  · intro E e
    obtain ⟨i,h,k⟩ := mem_biUnion.mp e
    exact c i h E k
  · intro P p
    obtain ⟨i,h,k⟩ := all _ p
    exact Pays.mono (d i h P k) (subset_biUnion_of_mem C h)
  intro P p
  exact mem_biUnion.mpr (all _ p)

theorem arrivals_by_row (m : MaximalSize F M) (sz : Uniform 4 F) (v : α) :
    tau 2 (arrive v F M) ≤ ∑ U ∈ M, tau 2 (block v F M U) ∧
    (arrive v F M).card ≤ ∑ U ∈ M, (block v F M U).card := by
  apply gather M (block v F M) (fun _ _ => block_size sz)
  intro T t
  obtain ⟨U,u,p,vu⟩ := arrival_private m sz t
  exact ⟨U,u,in_block.mpr ⟨vu,(at_link.mp (arrives.mp t).1).1,p⟩⟩

def due (F M : Family α) (v : α) := max (tau 2 (Link v F)) (3*(Link v M).card)

theorem first_sum (m : MaximalSize F M) (sz : Uniform 4 F) :
    (∑ v ∈ pts F, due F M v) ≤ 13 * M.card + ((pts F).card-5)*books F M + others F M := by
  calc
    _ ≤ ∑ v ∈ pts F, (3*(Link v M).card + ∑ U ∈ M, tau 2 (block v F M U)) := by
        apply sum_le_sum
        intro v _
        exact max_le ((arrival_price (r:=2) sz m.1 v).trans
          (Nat.add_le_add_left (arrivals_by_row m sz v).1 _)) (Nat.le_add_right _ _)
    _ = 3 * (4 * M.card) + ∑ U ∈ M, ∑ v ∈ pts F, tau 2 (block v F M U) := by
        rw [sum_add_distrib,←mul_sum,degree_sum m sz,sum_comm]
    _ ≤ 3 * (4 * M.card) +
        ∑ U ∈ M, (1+((pts F).card-5)*book F M U + several F M U) :=
        Nat.add_le_add_left (sum_le_sum fun _ u => (row_sums m sz u).1) _
    _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,←mul_sum]
        simp only [books,others,sum_const,smul_eq_mul,mul_one]
        ring

theorem second_sum (m : MaximalSize F M) (sz : Uniform 4 F) :
    (∑ v ∈ pts F, (arrive v F M).card) ≤
      M.card + ((pts F).card-5)*books F M + 3*others F M := by
  calc
    _ ≤ ∑ v ∈ pts F, ∑ U ∈ M, (block v F M U).card :=
        sum_le_sum fun _ _ => (arrivals_by_row m sz _).2
    _ = ∑ U ∈ M, ∑ v ∈ pts F, (block v F M U).card := sum_comm
    _ ≤ ∑ U ∈ M, (1+((pts F).card-5)*book F M U + 3*several F M U) :=
        sum_le_sum fun _ u => (row_sums m sz u).2
    _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum]
        simp only [books,others,sum_const,smul_eq_mul,mul_one]

end Sauer.Links
