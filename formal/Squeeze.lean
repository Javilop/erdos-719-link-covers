import Volume
import Narrow

/- The global squeeze uses a single weighted price instead of enumerating the exceptional points. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

theorem Expensive.floor (x : Expensive H) (nine : NineCheck)
    (graph : LinkGraphCheck) (cut : CutGraphCheck) (size : (pts H).card ≤ 12) :
    ((pts H).card ≤ 11 → 63 ≤ H.card) ∧ 193 ≤ 2*H.card + 3*tau 2 H := by
  obtain ⟨f,g⟩ := assign (by decide : 0 < 12) size
  have y := x.move g
  obtain ⟨a,b⟩ := y.base (nine_transfer nine) graph cut
  rw [g.nup_eq,g.row_count inside_pts] at a
  rw [g.nup_eq,g.row_count inside_pts,g.support] at b
  have ten := x.ten
  constructor
  · intro l
    have := b l
    omega
  have := x.high
  by_cases p : nup H = 10
  · have c := y.extra (nine_transfer nine) graph cut (g.nup_eq.trans p)
    rw [g.row_count inside_pts] at c
    omega
  omega

theorem Bad.impossible12 (h : Bad F) (nine : NineCheck)
    (graph : LinkGraphCheck) (cut : CutGraphCheck) (limit : Limited 19 F)
    (eq : (pts F).card = 12) : False := by
  have lb : (∑ _v ∈ pts F, 63) ≤ ∑ v ∈ pts F, (Link v F).card := by
    refine sum_le_sum ?_
    intro v p
    have := card_lt_card (link_strict p)
    exact ((h.expensive (nine_transfer nine) p).floor nine graph cut (by omega)).1 (by omega)
  rw [sum_const,smul_eq_mul,eq,link_card_sum h.sz] at lb
  have := upper12 h.sz limit eq.le
  omega

theorem Bad.impossible13 (h : Bad F) (nine : NineCheck)
    (graph : LinkGraphCheck) (cut : CutGraphCheck) (limit : Limited 19 F)
    (eq : (pts F).card = 13) : False := by
  have low : UpToNine α := nine_transfer nine
  have ub := h.total13 low (nine_pays_ten low) (nup_bound.mp limit) eq
  have lb : (∑ _v ∈ pts F, 193) ≤
      ∑ v ∈ pts F, (2*(Link v F).card + 3*tau 2 (Link v F)) := by
    refine sum_le_sum ?_
    intro v p
    have := card_lt_card (link_strict p)
    exact ((h.expensive low p).floor nine graph cut (by omega)).2
  rw [sum_const,smul_eq_mul,eq,sum_add_distrib,←mul_sum,←mul_sum,link_card_sum h.sz] at lb
  have := upper13 h.sz limit eq.le
  omega

theorem through_nineteen (nine : NineCheck) (graph : LinkGraphCheck) (cut : CutGraphCheck)
    (F : Family α) (sz : Uniform 4 F) (cap : Limited 19 F) : Paid 3 F := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_contra denial
    have h : Bad F := by
      refine ⟨sz,lt_of_not_ge (mt (paid_iff sz).mpr denial),?_⟩
      intro G g
      exact ih G g (fun _ z => sz _ (g.1 z)) (fun _ k => cap _ (k.trans g.1))
    have low : UpToNine α := nine_transfer nine
    rcases h.small_order low (nine_pays_ten low) (nup_bound.mp cap) with e|e
    · exact h.impossible12 nine graph cut cap e
    · exact h.impossible13 nine graph cut cap e


end Sauer.Links
