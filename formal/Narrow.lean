import Nine

/- Second supplement, Sections 6 and 10. Only orders twelve and thirteen remain. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

theorem Bad.six_books (h : Bad F) (m : MaximalSize F M) (cap : M.card ≤ 19)
    (six : books F M = 6) : quietRows F M + books F M = M.card := by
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

theorem Bad.bill19 (h : Bad F) (ten : WeakTriples α 10)
    (cap : nup F ≤ 19) (m : MaximalSize F M) :
    (∑ v ∈ pts F, bill v F M) ≤ 265 + 6*((pts F).card-10) ∧
    ((pts F).card = 13 → (∑ v ∈ pts F, bill v F M) ≤ 280) := by
  have n := h.large ten
  have ub := total_bill m h.sz n
  have e := h.save m (lemma_six F M h.sz m)
  rw [max_nup m] at cap
  have eq : ((pts F).card-7)*books F M = ((pts F).card-10)*books F M + 3*books F M := by
    rw [←add_mul,show (pts F).card-10+3 = (pts F).card-7 by omega]
  rw [eq] at ub
  have k := Nat.mul_le_mul_left ((pts F).card-10) (show books F M ≤ 6 by omega)
  constructor
  · omega
  intro t
  rw [t] at ub
  by_cases f : books F M = 6
  · have := h.six_books m cap f
    omega
  omega

theorem Bad.small_order (h : Bad F) (low : UpToNine α) (ten : WeakTriples α 10)
    (cap : nup F ≤ 19) : (pts F).card = 12 ∨ (pts F).card = 13 := by
  obtain ⟨M,m⟩ := pack_exists F
  have ub := (h.bill19 ten cap m).1
  have lb : 21*(pts F).card ≤ ∑ v ∈ pts F, bill v F M := by
    calc
      _ = ∑ _v ∈ pts F, 21 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun v p => (h.ten low p).2.trans (bills m h.sz v).1
  have := h.large ten
  omega

theorem Bad.total13 (h : Bad F) (low : UpToNine α) (ten : WeakTriples α 10)
    (cap : nup F ≤ 19) (order : (pts F).card = 13) :
    (∑ v ∈ pts F, tau 2 (Link v F)) ≤ 277 := by
  have ex : ∃ v ∈ pts F, tau 2 (Link v F) ≤ 21 := by
    by_contra! deny
    obtain ⟨M,m⟩ := pack_exists F
    have ub := (h.bill19 ten cap m).2 order
    have lb : 22*(pts F).card ≤ ∑ v ∈ pts F, bill v F M := by
      calc
        _ = ∑ _v ∈ pts F, 22 := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum fun v p => (show 22 ≤ tau 2 (Link v F) from deny v p).trans
          (bills m h.sz v).1
    omega
  obtain ⟨v,p,t⟩ := ex
  obtain ⟨M,m,l,e⟩ := h.extend_ten low p t
  have ub := (h.bill19 ten cap m).2 order
  have big := h.heavy_price p m l e
  have a : ∑ x ∈ pts F, (tau 2 (Link x F) + if x=v then 3 else 0) ≤
      ∑ x ∈ pts F, bill x F M := by
    refine sum_le_sum ?_
    intro x _
    by_cases c : x=v
    · subst x
      rw [if_pos rfl]
      omega
    rw [if_neg c,add_zero]
    exact (bills m h.sz x).1
  rw [sum_add_distrib] at a
  simp only [sum_ite_eq',if_pos p] at a
  omega


end Sauer.Links
