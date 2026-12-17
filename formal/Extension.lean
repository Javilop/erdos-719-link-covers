import Fourteen
import Sixteen

/- Both finite premises are explicit parameters. The eight-row premise is on Fin 17. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

def EightCheck : Prop :=
  ∀ H : Family (Fin 17), Uniform 3 H → Limited 8 H → Paid 2 H

theorem eight_transfer (eight : EightCheck) : UpToEight α := finite_triples 8 eight

theorem new_four_bound (ten : TenCheck) (eight : EightCheck)
    (A : Family α) (sz : Uniform 4 A) (limit : Limited 16 A ∨ (pts A).card ≤ 11) :
    Paid 3 A := by
  rcases limit with m|n
  · exact through_sixteen (eight_transfer eight) (ten_transfer ten) A sz m
  exact on_points (ten_transfer ten) sz n

theorem new_local_cover (ten : TenCheck) (eight : EightCheck) (hr : 3 ≤ r)
    (sz : Uniform (r+1) F) (cap : Mixed r 16 11 F) :
    Paid r F :=
  mixed_transfer (new_four_bound ten eight) hr sz cap

variable {n : ℕ} {G : Family (Fin n)}

/-- Both finite triple inputs are explicit hypotheses, not axioms. -/
theorem erdos_719_local_sixteen (ten : TenCheck) (eight : EightCheck)
    (hr : 3 ≤ r) (h : G.IsUniform r) (cap : Mixed r 16 11 (simplices G r)) :
    ∃ D : Finset (Finset (Fin n)), G.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) :=
  corollary (new_four_bound ten eight) hr h cap

theorem erdos_719_sixteen (ten : TenCheck) (eight : EightCheck)
    (hr : 3 ≤ r) (h : G.IsUniform r)
    (cap : ∀ M ⊆ simplices G r, Packed M → M.card ≤ 16) :
    ∃ D : Finset (Finset (Fin n)), G.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) :=
  erdos_719_local_sixteen ten eight hr h (Mixed.by_packing cap)


end Sauer.Links
