import Support
import Back
import Buy

/- The two finite triple statements imply the four-set results and the decomposition bounds. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

/-- The remaining ordinary triple bound on a fixed finite type. -/
def SevenCheck : Prop :=
  ∀ H : Family (Fin 15), Uniform 3 H → Limited 7 H → Paid 2 H

/-- Uniform in the ground set size. The proof reduces the ordinary cover bound
    at packing number b to at most 2b+1 points. -/
theorem finite_triples (b : ℕ)
    (check : ∀ H : Family (Fin (2*b+1)), Uniform 3 H → Limited b H → Paid 2 H) :
    ∀ H : Family α, Uniform 3 H → Limited b H → Paid 2 H := by
  intro H sz cap
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_contra denial
    have fail : Failure H := by
      refine ⟨sz,denial,?_⟩
      intro A a
      exact ih A a (fun _ x => sz _ (a.1 x)) (fun _ k => cap _ (k.trans a.1))
    have points := support_bound fail
    have limit := nup_bound.mp cap
    obtain ⟨f,g⟩ := assign (show 0 < 2*b+1 by omega)
      (show (pts H).card ≤ 2*b+1 by omega)
    exact denial (paid_transfer g (check _ (g.uniform inside_pts sz) (on_renamed g cap)))

theorem seven_transfer (seven : SevenCheck) : LowTriples α := finite_triples 7 seven

theorem four_bound (ten : TenCheck) (seven : SevenCheck)
    (A : Family α) (sz : Uniform 4 A) (limit : Limited 14 A ∨ (pts A).card ≤ 11) :
    Paid 3 A := by
  rcases limit with m|n
  · exact through_fourteen (seven_transfer seven) (ten_transfer ten) A sz m
  exact on_points (ten_transfer ten) sz n

theorem local_cover (ten : TenCheck) (seven : SevenCheck) (hr : 3 ≤ r)
    (sz : Uniform (r+1) F) (cap : Mixed r 14 11 F) :
    Paid r F :=
  mixed_transfer (four_bound ten seven) hr sz cap

variable {n : ℕ} {G : Family (Fin n)}

/-- Both finite triple inputs are explicit hypotheses, not axioms. -/
theorem erdos_719_local (ten : TenCheck) (seven : SevenCheck)
    (hr : 3 ≤ r) (h : G.IsUniform r) (cap : Mixed r 14 11 (simplices G r)) :
    ∃ D : Finset (Finset (Fin n)), G.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) :=
  corollary (four_bound ten seven) hr h cap

theorem erdos_719_fourteen (ten : TenCheck) (seven : SevenCheck)
    (hr : 3 ≤ r) (h : G.IsUniform r)
    (cap : ∀ M ⊆ simplices G r, Packed M → M.card ≤ 14) :
    ∃ D : Finset (Finset (Fin n)), G.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) :=
  erdos_719_local ten seven hr h (Mixed.by_packing cap)

theorem erdos_719_eleven (ten : TenCheck)
    (hn : n ≤ 11) (h : G.IsUniform 3) :
    ∃ D : Finset (Finset (Fin n)), G.IsCompleteHypergraphDecomposition 3 D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n 3 4 :=
  erdos_719_at_most_eight_extra ten le_rfl hn h

end Sauer.Links
