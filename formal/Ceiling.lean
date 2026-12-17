import Orbit
import Twelve
import Thirteen

/- Density ceiling from the two block systems. The averaging step is fully formal. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

theorem cap_by_blocks {n : ℕ} (hn : 0 < n) (sz : Uniform 4 F)
    (ord : (pts F).card ≤ n) (lim : Limited b F)
    {B : Family (Fin n)} {k : ℕ} (cnt : B.card = k) (pos : 0 < k)
    (u : Uniform 4 B) (p : Packed B) :
    F.card*k ≤ n.choose 4 * b := by
  obtain ⟨f,g⟩ := assign hn ord
  have ra := average_pack (g.uniform inside_pts sz) (on_renamed g lim)
    u p (card_pos.mp (by omega))
  rwa [g.row_count inside_pts,cnt,Fintype.card_fin] at ra

theorem upper12 (sz : Uniform 4 F) (cap : Limited 19 F) (ord : (pts F).card ≤ 12) :
    F.card ≤ 184 := by
  obtain ⟨c,u,p⟩ := blocksTwelve_spec
  have z := cap_by_blocks (by decide) sz ord cap c (by decide) u p
  rw [show Nat.choose 12 4 = 495 by decide] at z
  omega

theorem upper13 (sz : Uniform 4 F) (cap : Limited 19 F) (ord : (pts F).card ≤ 13) :
    F.card ≤ 209 := by
  obtain ⟨c,u,p⟩ := blocksThirteen_spec
  have z := cap_by_blocks (by decide) sz ord cap c (by decide) u p
  rw [show Nat.choose 13 4 = 715 by decide] at z
  omega

theorem link_card_sum (sz : Uniform r F) : (∑ v ∈ pts F, (Link v F).card) = r*F.card := by
  rw [link_count]
  calc
    _ = ∑ _P ∈ F, r := by
      apply sum_congr rfl
      intro P p
      have sub : P ⊆ pts F := inside_pts _ p
      have same : ((pts F).filter fun v => v ∈ P) = P :=
        Finset.ext fun x => mem_filter.trans ⟨And.right,fun a => ⟨sub a,a⟩⟩
      rw [same,sz _ p]
    _ = _ := by simp [Nat.mul_comm]


end Sauer.Links
