import LowerBill

/- Supplement, Section 6. The four-set bound through packing sixteen. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

theorem Bad.bill_upper (h : Bad F) (ten : WeakTriples α 10)
    (cap : nup F ≤ 16) (m : MaximalSize F M) :
    (∑ v ∈ pts F, bill v F M) ≤ 223 + 5*((pts F).card-10) ∧
    ((pts F).card = 12 → (∑ v ∈ pts F, bill v F M) ≤ 231) := by
  have n := h.large ten
  have ub := total_bill m h.sz n
  have e := h.save m (lemma_six F M h.sz m)
  rw [max_nup m] at cap
  have eq : ((pts F).card-7)*books F M = ((pts F).card-10)*books F M + 3*books F M := by
    rw [←add_mul,show (pts F).card-10+3 = (pts F).card-7 by omega]
  rw [eq] at ub
  have k := Nat.mul_le_mul_left ((pts F).card-10) (show books F M ≤ 5 by omega)
  constructor
  · omega
  intro t
  rw [t] at ub
  by_cases f : books F M = 5
  · have := h.five_books m cap f
    omega
  omega

theorem Bad.little (h : Bad F) (low : UpToEight α) (ten : WeakTriples α 10)
    (cap : nup F ≤ 16) (m : MaximalSize F M) :
    (pts F).card = 12 ∧ ∃ x ∈ pts F, tau 2 (Link x F) ≤ 19 := by
  obtain ⟨ub,bound⟩ := h.bill_upper ten cap m
  have big := h.large ten
  have lb : 19*(pts F).card ≤ ∑ v ∈ pts F, bill v F M := by
    calc
      _ = ∑ _v ∈ pts F, 19 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun v p => (h.nine low p).2.trans (bills m h.sz v).1
  have n : (pts F).card = 12 := by omega
  refine ⟨n,?_⟩
  by_contra! deny
  have l : 20*(pts F).card ≤ ∑ v ∈ pts F, bill v F M := by
    calc
      _ = ∑ _v ∈ pts F, 20 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun v p => (show 20 ≤ tau 2 (Link v F) from deny v p).trans
        (bills m h.sz v).1
  omega

theorem through_sixteen (low : UpToEight α) (ten : WeakTriples α 10) :
    FourBound α 16 := by
  intro F sz cp
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_contra fail
    have bad : Bad F := by
      refine ⟨sz,lt_of_not_ge (mt (paid_iff sz).mpr fail),?_⟩
      intro G g
      exact ih G g (fun _ z => sz _ (g.1 z)) (fun _ k => cp _ (k.trans g.1))
    have cap := nup_bound.mp cp
    obtain ⟨N,n⟩ := pack_exists F
    obtain ⟨order,x,p,t⟩ := bad.little low ten cap n
    obtain ⟨M,m,l,e⟩ := bad.project low p t
    have ub := (bad.bill_upper ten cap m).2 order
    have lb : 19*(pts F).card + 4 ≤ ∑ v ∈ pts F, bill v F M := by
      apply beyond_one x p
      · intro w q
        exact (bad.nine low q).2.trans (bills m sz w).1
      exact bad.project_price p m l e
    omega

end Sauer.Links
