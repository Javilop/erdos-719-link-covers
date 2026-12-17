import Totals
import Obstruction

/- Section 12. The two estimates force 46 arrivals into 45 places. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

def Economy (F M : Family α) :=
  tau 3 F + 3*books F M + others F M ≤ 4*M.card

theorem Bad.save (h : Bad F) (m : MaximalSize F M) (price : Economy F M) :
    3*books F M + others F M < M.card := by
  have wrong := h.fail
  rw [max_nup m] at wrong
  unfold Economy at price
  omega

theorem Bad.pin (h : Bad F) (low : LowTriples α) (ten : WeakTriples α 10)
    (cap : nup F ≤ 14) (m : MaximalSize F M) (price : Economy F M) :
    (pts F).card = 12 ∧ M.card = 14 ∧
    (∑ v ∈ pts F, due F M v) ≤ 195 + 4*books F M ∧ books F M ≤ 4 := by
  have save := h.save m price
  have big := h.large ten
  rw [max_nup m] at cap
  have ub := first_sum m h.sz
  have lb : 17*(pts F).card ≤ ∑ v ∈ pts F, due F M v := by
    calc
      _ = ∑ _v ∈ pts F, 17 := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro v p
        obtain ⟨a,b⟩ := h.needs low p
        exact le_trans (show 17 ≤ tau 2 (Link v F) by omega) (le_max_left _ _)
  have book4 : books F M ≤ 4 := by omega
  have t := Nat.mul_le_mul_left ((pts F).card-8) book4
  have eq : ((pts F).card-5)*books F M = ((pts F).card-8)*books F M + 3*books F M := by
    rw [←add_mul,show (pts F).card-8+3 = (pts F).card-5 by omega]
  have n : (pts F).card = 12 := by omega
  have n' : (pts F).card - 5 = 7 := by omega
  rw [n'] at ub
  refine ⟨n,by omega,by omega,book4⟩

theorem Bad.extract (h : Bad F) (low : LowTriples α) (ten : WeakTriples α 10)
    (cap : nup F ≤ 14) (m : MaximalSize F M) (price : Economy F M) :
    ∃ B, MaximalSize F B ∧ ∃ x ∈ pts F, 8 ≤ (Link x B).card := by
  obtain ⟨n,_,ub,b⟩ := h.pin low ten cap m price
  have ex : ∃ v ∈ pts F, tau 2 (Link v F) ≤ 19 := by
    by_contra! big
    have e : 20*(pts F).card ≤ ∑ v ∈ pts F, due F M v := by
      calc
        _ = ∑ _v ∈ pts F, 20 := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum fun v hv => (show 20 ≤ tau 2 (Link v F) from big _ hv).trans
          (le_max_left _ _)
    omega
  obtain ⟨v,p,t⟩ := ex
  obtain ⟨B,hB,e⟩ := h.high low p t
  exact ⟨B,hB,v,p,e⟩

theorem beyond_one {X : Finset α} (x : α) (hx : x ∈ X) (f : α → ℕ) {a b : ℕ}
    (minimum : ∀ v ∈ X, a ≤ f v) (atx : a+b ≤ f x) : a*X.card+b ≤ ∑ v ∈ X, f v := by
  have c := card_pos.mpr (show X.Nonempty from ⟨_,hx⟩)
  have e : a + a*(X.erase x).card = a*X.card := by
    calc
      _ = a * (1+(X.erase x).card) := by ring
      _ = _ := by rw [show 1+(X.erase x).card = X.card by rw [card_erase_of_mem hx]; omega]
  have h : a*(X.erase x).card ≤ ∑ v ∈ X.erase x, f v := by
    calc
      _ = ∑ _v ∈ X.erase x, a := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun v hv => minimum v (mem_of_mem_erase hv)
  rw [←add_sum_erase X f hx]
  omega

theorem Bad.impossible (h : Bad F) (low : LowTriples α) (ten : WeakTriples α 10)
    (cap : nup F ≤ 14) (m : MaximalSize F M) (price : Economy F M)
    (x : α) (hx : x ∈ pts F) (big : 8 ≤ (Link x M).card) : False := by
  obtain ⟨n,e,ub,_⟩ := h.pin low ten cap m price
  have l : 17*(pts F).card+7 ≤ ∑ v ∈ pts F, due F M v := by
    apply beyond_one x hx
    · intro v p
      obtain ⟨i,j⟩ := h.needs low p
      exact le_trans (show 17 ≤ tau 2 (Link v F) by omega) (le_max_left _ _)
    exact le_trans (show 17+7 ≤ 3*(Link x M).card by omega) (le_max_right _ _)
  have save := h.save m price
  have ub' := second_sum m h.sz
  rw [n] at ub'
  have l' : 26*(pts F).card+14 ≤
      ∑ v ∈ pts F, ((arrive v F M).card + 5*(Link v M).card) := by
    apply beyond_one x hx
    · intro v p
      obtain ⟨i,j⟩ := h.needs low p
      have a := arrival_bound m v
      have c := greedy (r:=2) (arrival_sz h.sz (M:=M) (v:=v))
      have d := arrival_price (r:=2) h.sz m.1 v
      omega
    omega
  rw [sum_add_distrib,←mul_sum,degree_sum m h.sz] at l'
  omega

theorem using_economy (low : LowTriples α) (ten : WeakTriples α 10)
    (rule : ∀ F M : Family α, Uniform 4 F → MaximalSize F M → Economy F M) :
    FourBound α 14 := by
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
    obtain ⟨M,m,x,h,w⟩ := bad.extract low ten cap n (rule _ _ sz n)
    exact bad.impossible low ten cap m (rule _ _ sz m) x h w

end Sauer.Links
