import Squeeze

/- The second supplement. No bespoke covering check on ten vertices is required. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

theorem final_four_bound (nine : NineCheck) (graph : LinkGraphCheck) (cut : CutGraphCheck)
    (A : Family α) (sz : Uniform 4 A) (limit : Limited 19 A ∨ (pts A).card ≤ 11) :
    Paid 3 A := by
  rcases limit with m|n
  · exact through_nineteen nine graph cut A sz m
  exact on_points (nine_pays_ten (nine_transfer nine)) sz n

theorem nineteen_local_cover (nine : NineCheck) (graph : LinkGraphCheck) (cut : CutGraphCheck) (hr : 3 ≤ r)
    (sz : Uniform (r+1) F) (cap : Mixed r 19 11 F) :
    Paid r F :=
  mixed_transfer (final_four_bound nine graph cut) hr sz cap

variable {n : ℕ} {G : Family (Fin n)}

/-- All three finite inputs are explicit hypotheses, not axioms. -/
theorem erdos_719_local_nineteen (nine : NineCheck) (graph : LinkGraphCheck) (cut : CutGraphCheck)
    (hr : 3 ≤ r) (h : G.IsUniform r) (cap : Mixed r 19 11 (simplices G r)) :
    ∃ D : Finset (Finset (Fin n)), G.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) :=
  corollary (final_four_bound nine graph cut) hr h cap

theorem erdos_719_nineteen (nine : NineCheck) (graph : LinkGraphCheck) (cut : CutGraphCheck)
    (hr : 3 ≤ r) (h : G.IsUniform r)
    (cap : ∀ M ⊆ simplices G r, Packed M → M.card ≤ 19) :
    ∃ D : Finset (Finset (Fin n)), G.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) :=
  erdos_719_local_nineteen nine graph cut hr h (Mixed.by_packing cap)




end Sauer.Links
