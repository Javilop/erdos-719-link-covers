import Extension

/- Second supplement, Sections 2–6. Ordinary nine-row input and lower link prices. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

def NineCheck : Prop :=
  ∀ H : Family (Fin 19), Uniform 3 H → Limited 9 H → Paid 2 H

def UpToNine (α : Type*) [LinearOrder α] :=
  ∀ H : Family α, Uniform 3 H → Limited 9 H → Paid 2 H

theorem nine_transfer (nine : NineCheck) : UpToNine α := finite_triples 9 nine

theorem Bad.ten (h : Bad F) (low : UpToNine α) (p : v ∈ pts F) :
    10 ≤ nup (Link v F) ∧ 21 ≤ tau 2 (Link v F) := by
  obtain ⟨M,m⟩ := pack_exists (Link v F)
  obtain ⟨a,b⟩ := h.at_point p m
  have large : 10 ≤ nup (Link v F) := by
    by_contra! s
    have sz : Uniform 3 (Link v F) := at_link_size h.sz
    have := (paid_iff sz).mp (low _ sz (nup_bound.mpr (by omega)))
    omega
  exact ⟨large,by omega⟩

theorem Bad.extend_ten (h : Bad F) (low : UpToNine α) (p : v ∈ pts F)
    (small : tau 2 (Link v F) ≤ 21) :
    ∃ B, MaximalSize F B ∧ MaximalSize (Link v F) (Link v B) ∧ (Link v B).card = 10 := by
  obtain ⟨M,m⟩ := pack_exists (Link v F)
  obtain ⟨N,n⟩ := pack_exists (Residue v F M)
  obtain ⟨a,b⟩ := h.at_point p m
  let B := M.image (insert v) ∪ N
  obtain ⟨f,g,s,k⟩ := glue_max m.1 n.1 m.2.1 n.2.1
  have e := (h.ten low p).1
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

theorem Bad.heavy_price (h : Bad F) (p : v ∈ pts F) (m : MaximalSize F M)
    (proj : MaximalSize (Link v F) (Link v M)) (ten_rows : (Link v M).card = 10) :
    24 ≤ bill v F M := by
  obtain ⟨a,b⟩ := h.without_rows p proj
  rw [max_nup proj,ten_rows] at a b
  have high := (bills m h.sz v).2
  have empty : arrive v F M = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro X x
    obtain ⟨t,z⟩ := arrives.mp x
    obtain ⟨U,u,c⟩ := proj.hit t
    exact z U u c
  have total := bill_count v F M
  rw [empty,tau_nil,ten_rows] at total
  omega


end Sauer.Links
