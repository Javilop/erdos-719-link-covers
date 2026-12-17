import Net

/- A bound on the sum of all link prices, and a restriction in case of equality. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

theorem total_bill (m : MaximalSize F M) (sz : Uniform 4 F) (n : 12 ≤ (pts F).card) :
    (∑ v ∈ pts F, bill v F M) + quietRows F M ≤
    13*M.card + ((pts F).card-7)*books F M + others F M := by
  let R := ∑ U ∈ M, fat F M U
  have r : R ≤ ∑ v ∈ pts F, (discount v F M).card := discount_count m sz
  have a : (∑ v ∈ pts F, bill v F M) + 2 * R ≤
      3 * (4 * M.card) + ∑ U ∈ M, ∑ v ∈ pts F, tau 2 (block v F M U) := by
    calc
      _ ≤ (∑ v ∈ pts F, bill v F M) + 2*(∑ v ∈ pts F, (discount v F M).card) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 r) _
      _ = ∑ v ∈ pts F, (3*(Link v M).card + tau 2 (arrive v F M)) := by
        rw [mul_sum,←sum_add_distrib]
        exact sum_congr rfl fun v _ => bill_count v F M
      _ ≤ ∑ v ∈ pts F, (3*(Link v M).card + ∑ U ∈ M, tau 2 (block v F M U)) :=
        sum_le_sum fun v _ => Nat.add_le_add_left (arrivals_by_row m sz v).1 _
      _ = _ := by rw [sum_add_distrib,←mul_sum,degree_sum m sz,sum_comm]
  have c := sum_le_sum (s:=M) (fun U u => row_net m sz (U:=U) u n)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,←mul_sum] at c
  unfold books others quietRows
  unfold R at a
  omega

theorem Bad.five_books (h : Bad F) (m : MaximalSize F M) (cap : M.card ≤ 16)
    (five : books F M = 5) : quietRows F M + books F M = M.card := by
  have e := h.save m (lemma_six F M h.sz m)
  have f := h.fail
  rw [max_nup m] at f
  have q : ∀ U ∈ M, emptyRow F M U + book F M U = 1 := by
    intro U u
    have z : several F M U ≤ others F M :=
      single_le_sum (f:=several F M) (fun _ _ => Nat.zero_le _) u
    by_cases k : book F M U = 1
    · have a : 3 ≤ (alts F M U).card ∧ (marks M F U).card ≤ 1 := by
        simpa [book] using k
      simp [emptyRow,k,show (alts F M U).card ≠ 0 by omega]
    have zero : book F M U = 0 := by unfold book at k ⊢; split_ifs at k ⊢ <;> omega
    have nz : (alts F M U).card < 2 := by
      by_contra! a
      rw [several,if_pos ⟨a,zero⟩] at z
      omega
    have none : (alts F M U).card = 0 := by
      by_contra y
      have := single_bonus m h.sz u (show (alts F M U).card = 1 by omega)
      omega
    simp [emptyRow,none,zero]
  have ex := sum_congr (s₁:=M) rfl q
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at ex
  exact ex

end Sauer.Links
