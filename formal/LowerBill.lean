import AllBills

/- The lower bound also holds when deleting any maximum in the link. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

def UpToEight (α : Type*) [LinearOrder α] :=
  ∀ H : Family α, Uniform 3 H → Limited 8 H → Paid 2 H

theorem Bad.without_rows (h : Bad F) (p : v ∈ pts F)
    (m : MaximalSize (Link v F) M) :
    nup (Link v F) + nup (Residue v F M) ≤ nup F ∧
    3 * nup F + 1 ≤ nup (Link v F) + tau 2 (Link v F \ M) + 3*nup (Residue v F M) := by
  have pr := proper_residue p M
  have ur : Uniform 4 (Residue v F M) := fun _ e => h.sz _ (pr.1 e)
  obtain ⟨N,n⟩ := pack_exists (Residue v F M)
  obtain ⟨f,g,a,_⟩ := glue_max m.1 n.1 m.2.1 n.2.1
  have mn := nup_ge f g
  obtain ⟨C,c,d,t⟩ := tau_witness (r:=2) (F:=Link v F \ M)
    (fun _ x => at_link_size h.sz _ (mem_sdiff.mp x).1)
  obtain ⟨D,e,y,z⟩ := tau_witness (r:=3) ur
  have l := (paid_iff ur).mp (h.small _ pr)
  have pay : tau 3 F ≤ C.card + M.card + D.card :=
    tau_le (combine_cost h.sz m.1 c d e y)
  have bad := h.fail
  rw [max_nup n] at l
  rw [max_nup m,max_nup n]
  constructor <;> omega

theorem Bad.nine (h : Bad F) (low : UpToEight α) (p : v ∈ pts F) :
    9 ≤ nup (Link v F) ∧ 19 ≤ tau 2 (Link v F) := by
  obtain ⟨M,m⟩ := pack_exists (Link v F)
  obtain ⟨a,b⟩ := h.at_point p m
  have large : 9 ≤ nup (Link v F) := by
    by_contra! s
    have sz : Uniform 3 (Link v F) := at_link_size h.sz
    have := (paid_iff sz).mp (low _ sz (nup_bound.mpr (by omega)))
    omega
  exact ⟨large,by omega⟩

theorem Bad.project (h : Bad F) (low : UpToEight α) (p : v ∈ pts F)
    (small : tau 2 (Link v F) ≤ 19) :
    ∃ B, MaximalSize F B ∧ MaximalSize (Link v F) (Link v B) ∧ (Link v B).card = 9 := by
  obtain ⟨M,m⟩ := pack_exists (Link v F)
  obtain ⟨N,n⟩ := pack_exists (Residue v F M)
  obtain ⟨a,b⟩ := h.at_point p m
  let B := M.image (insert v) ∪ N
  obtain ⟨f,g,s,k⟩ := glue_max m.1 n.1 m.2.1 n.2.1
  have e := (h.nine low p).1
  rw [max_nup m,max_nup n] at a b
  rw [max_nup m] at e
  have pack : MaximalSize F B := by
    refine ⟨f,g,?_⟩
    intro X sub pk
    have := nup_ge sub pk
    unfold B
    omega
  have size := card_le_card k
  have max : MaximalSize (Link v F) (Link v B) :=
    ⟨link_sub f,link_packed g,fun _ x y => (m.2.2 _ x y).trans size⟩
  have old := max_nup max
  rw [max_nup m] at old
  exact ⟨B,pack,max,by omega⟩

theorem Bad.project_price (h : Bad F) (p : v ∈ pts F) (m : MaximalSize F M)
    (proj : MaximalSize (Link v F) (Link v M)) (nine : (Link v M).card = 9) :
    23 ≤ bill v F M := by
  obtain ⟨a,b⟩ := h.without_rows p proj
  rw [max_nup proj,nine] at a b
  have high := (bills m h.sz v).2
  have empty : arrive v F M = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro X x
    obtain ⟨t,z⟩ := arrives.mp x
    obtain ⟨U,u,c⟩ := proj.hit t
    exact z U u c
  have total := bill_count v F M
  rw [empty,tau_nil,nine] at total
  omega

end Sauer.Links
