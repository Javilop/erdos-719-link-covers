import Bill
import OneMore

/- Summing the discounted prices over the vertices of the family. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

def emptyRow (F M : Family α) (U : Finset α) :=
  if (alts F M U).card = 0 then 1 else 0

def quietRows (F M : Family α) := ∑ U ∈ M, emptyRow F M U

theorem discount_count (m : MaximalSize F M) (sz : Uniform 4 F) :
    (∑ U ∈ M, fat F M U) ≤ ∑ v ∈ pts F, (discount v F M).card := by
  let L := fun v => M.filter (fun U => fat F M U = 1 ∧ v ∈ marks M F U)
  have by_row : ∀ U ∈ M, fat F M U ≤ ∑ v ∈ pts F, if U ∈ L v then 1 else 0 := by
    intro U u
    by_cases g : fat F M U = 1
    · obtain ⟨a,_,_⟩ := fat_info g
      obtain ⟨P,p⟩ := card_pos.mp (show 0 < (alts F M U).card by omega)
      obtain ⟨v,x,_⟩ := private_swap m sz u (is_alt.mp p)
      have t : v ∈ pts F := point_iff.mpr ⟨_,m.1 u,mark_sub x⟩
      have c : U ∈ L v := mem_filter.mpr ⟨u,g,x⟩
      exact le_trans (by simp [g,c]) (single_le_sum
        (f:=fun v => if U ∈ L v then 1 else 0) (fun _ _ => Nat.zero_le _) t)
    have val : fat F M U = 0 := by unfold fat at g ⊢; split_ifs at g ⊢ <;> omega
    rw [val]
    exact Nat.zero_le _
  apply le_trans (sum_le_sum by_row)
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  have sub : L v ⊆ M := filter_subset _ _
  have eq : (M.filter fun U => U ∈ L v) = L v :=
    Finset.ext fun U => mem_filter.trans ⟨And.right,fun x => ⟨sub x,x⟩⟩
  rw [sum_boole,eq,Nat.cast_id]
  have ok : ∀ U ∈ L v, v ∈ U := fun U u => mark_sub (mem_filter.mp u).2.2
  apply card_le_card_of_injOn (fun U => U.erase v)
  · intro U u
    obtain ⟨h,f⟩ := mem_filter.mp u
    apply mem_filter.mpr
    rw [insert_erase (ok _ u)]
    exact ⟨at_link.mpr ⟨notMem_erase _ _,by rwa [insert_erase (ok _ u)]⟩,f⟩
  intro U u V w eq
  have e := congrArg (insert v) eq
  simpa only [insert_erase (ok _ u),insert_erase (ok _ w)] using e

theorem row_net (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M)
    (n : 12 ≤ (pts F).card) :
    (∑ v ∈ pts F, tau 2 (block v F M U)) + emptyRow F M U ≤
      1+((pts F).card-7)*book F M U + several F M U + 2*fat F M U := by
  have cr : (∑ v ∈ pts F, tau 2 (block v F M U)) ≤ (alts F M U).card :=
    le_trans (sum_le_sum fun _ _ => tau_card (block_size sz)) (block_count F M U)
  by_cases g : book F M U = 1
  · have a : 3 ≤ (alts F M U).card ∧ (marks M F U).card ≤ 1 := by
      simpa [book] using g
    have l := spine_inj m sz u a.2
    rw [g,mul_one]
    unfold emptyRow fat
    rw [if_neg (by omega)]
    split <;> omega
  have z : book F M U = 0 := by unfold book at g ⊢; split_ifs at g ⊢ <;> omega
  have w := (row_sums m sz u).1
  rw [z,mul_zero] at w ⊢
  unfold emptyRow
  split <;> omega

end Sauer.Links
