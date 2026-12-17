import Locate
import Shadow

/- Graph statements in Sections 2 and 7–9. Both are bounded to graphs on Fin 12. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

/-- The irreducibility and deletion bounds. The final line is the
    weaker uniform consequence of the table, not a sharp table. -/
def LinkGraphCheck : Prop :=
  ∀ G : Family (Fin 12), Uniform 2 G → G.Nonempty → NoLinkReduction 1 G →
    let q := (pts G).card
    q ≤ 11 →
    5 ≤ q ∧ 4*(q+1) ≤ 3*G.card ∧
    (6 ≤ q → q ≤ 10 → q+5 ≤ G.card) ∧
    (Rich G → 2*q ≤ G.card + if q = 11 then 2 else 0)

def fullCost (Q : Family α) (v : α) := if (Link v Q).card = 11 then 2 else 0

/-- Cut bound for ordinary graphs. Section 7 proves the edge and
    eleven-point degree bounds. Section 9 pays for degree eleven. -/
def CutGraphCheck : Prop :=
  ∀ Q : Family (Fin 12), Uniform 2 Q → 11 ≤ (pts Q).card → (pts Q).card ≤ 12 →
    (∀ v ∈ pts Q, 5 ≤ (Link v Q).card) →
    (∀ A : Finset (Fin 12), 21 ≤ (internalEdges Q A).card) →
    51 ≤ Q.card ∧
    ((pts Q).card = 11 → ∀ v ∈ pts Q, 6 ≤ (Link v Q).card) ∧
    194 + (∑ v ∈ pts Q, fullCost Q v) ≤ 4*Q.card

/-- Only graphs on a fixed twelve-point alphabet occur from here on. -/
abbrev V12 := Fin 12
variable {A : Family V12}

structure Dense (A : Family V12) : Prop where
  sz : Uniform 3 A
  high : 21 ≤ tau 2 A
  irr : NoReduction 2 A

theorem Dense.order (d : Dense A) : 11 ≤ (pts A).card ∧ (pts A).card ≤ 12 := by
  constructor
  · by_contra! less
    have := pair_bisect d.sz (by omega)
    have := d.high
    omega
  · simpa only [V12,Fintype.card_fin] using card_le_univ (pts A)

theorem Dense.table (d : Dense A) (graph : LinkGraphCheck) {v : V12} (p : v ∈ pts A) :
    let q := (pts (Link v A)).card
    5 ≤ q ∧ 4*(q+1) ≤ 3*(Link v A).card ∧
    (6 ≤ q → q ≤ 10 → q+5 ≤ (Link v A).card) ∧
    (Rich (Link v A) → 2*q ≤ (Link v A).card + if q = 11 then 2 else 0) := by
  have lt := card_lt_card (link_strict p)
  have := d.order.2
  exact graph _ (at_link_size d.sz) (point_link p) (d.irr.lower d.sz v) (by omega)

theorem Dense.cuts (d : Dense A) (graph : LinkGraphCheck) (cut : CutGraphCheck) :
    51 ≤ (shadow A).card ∧
    ((pts A).card = 11 → ∀ v ∈ pts A, 6 ≤ (pts (Link v A)).card) ∧
    194 + (∑ v ∈ pts A, fullCost (shadow A) v) ≤ 4*(shadow A).card := by
  have b := cut (shadow A) (uniform_shadow A)
    (by rw [shadow_order d.sz]; exact d.order.1)
    (by rw [shadow_order d.sz]; exact d.order.2)
    (by rw [shadow_order d.sz]; intro v p; rw [degree_eq]; exact (d.table graph p).1)
    (fun Y => d.high.trans (shadow_cut d.sz Y))
  rw [shadow_order d.sz] at b
  simp only [degree_eq] at b
  exact b

theorem sum_degrees (sz : Uniform 3 H) :
    (∑ v ∈ pts H, (pts (Link v H)).card) = 2*(shadow H).card := by
  have t := link_card_sum (uniform_shadow H)
  simp only [degree_eq,shadow_order sz] at t
  exact t


end Sauer.Links
