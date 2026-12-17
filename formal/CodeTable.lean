import Geometry

/- The four entries of the survivor calculation, using only equalities of point names. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

variable {V : Finset α}
omit [LinearOrder α] in
theorem pair_unique {i u j w a b c d c' d' : α} (g : b = w → a ≠ j)
    (h : Clash i u a b j w c d) (k : Clash i u a b j w c' d') : c = c' ∧ d = d' := by
  unfold Clash at h k
  grind

omit [LinearOrder α] in
theorem three_impossible {i u j w l z k t a b c d c' d' f g : α} (j1 : j ≠ l) (j2 : j ≠ k)
    (j3 : l ≠ k) (w1 : w ≠ z) (w2 : w ≠ t) (w3 : z ≠ t)
    (h : Clash i u a b j w c d) (m : Clash i u a b l z c' d') (n : Clash i u a b k t f g) :
    False := by
  unfold Clash at h m n
  grind

omit [LinearOrder α] in
theorem survivors {i u j w k t a b c d e f g h l z : α} (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (uw : u ≠ w) (ut : u ≠ t) (wt : w ≠ t)
    (gc : g = c ∨ h = d) (le : l = e ∨ z = f)
    (gj : g ≠ j) (hw : h ≠ w) (lk : l ≠ k) (zt : z ≠ t)
    (p : Clash i u a b j w c d) (q : Clash i u a b k t e f) :
    ¬Clash j w g h k t l z ∧
    ∀ x y m n r s : α, x ≠ i → x ≠ j → x ≠ k → y ≠ u → y ≠ w → y ≠ t →
      (m = r ∨ n = s) → Clash j w g h x y m n → Clash k t l z x y r s → m = r ∧ n = s := by
  unfold Clash at *
  constructor
  · grind
  intro x y m n r s xi xj xk yu yw yt adj f1 f2
  grind

end Sauer.Links
