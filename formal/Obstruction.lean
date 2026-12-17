import Numbers

/- Lower bounds in a smallest counterexample, and a packing with high degree. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

def LowTriples (α : Type*) [LinearOrder α] :=
  ∀ H : Family α, Uniform 3 H → Limited 7 H → Paid 2 H

structure Bad (F : Family α) : Prop where
  sz : Uniform 4 F
  fail : 3 * nup F < tau 3 F
  small : ∀ H ⊂ F, Paid 3 H

theorem Bad.large (h : Bad F) (ten : WeakTriples α 10) : 12 ≤ (pts F).card := by
  by_contra! less
  exact h.fail.not_ge ((paid_iff h.sz).mp (on_points ten h.sz (by omega)))

theorem glue_max (sub : M ⊆ Link v F) (rest : N ⊆ Residue v F M)
    (pm : Packed M) (pn : Packed N) :
    let B := M.image (insert v) ∪ N
    B ⊆ F ∧ Packed B ∧ B.card = M.card+N.card ∧ M ⊆ Link v B := by
  have sep := cone_apart sub rest
  refine ⟨union_subset (image_subset_iff.mpr fun X x => (at_link.mp (sub x)).2)
    (fun _ z => (at_residue.mp (rest z)).1),sep.combine (cone_pack sub pm) pn,?_,?_⟩
  · rw [card_union_of_disjoint sep.disjoint,cone_size sub]
  intro X x
  exact at_link.mpr ⟨(at_link.mp (sub x)).1,mem_union_left _ (mem_image_of_mem (insert v) x)⟩

theorem Bad.at_point (h : Bad F) (p : v ∈ pts F)
    (m : MaximalSize (Link v F) M) :
    nup (Link v F) + nup (Residue v F M) ≤ nup F ∧
    3 * nup F + 1 ≤ nup (Link v F) + tau 2 (Link v F) + 3*nup (Residue v F M) := by
  have pr := proper_residue p M
  have ur : Uniform 4 (Residue v F M) := fun _ e => h.sz _ (pr.1 e)
  obtain ⟨N,n⟩ := pack_exists (Residue v F M)
  obtain ⟨f,g,a,_⟩ := glue_max m.1 n.1 m.2.1 n.2.1
  have mn := nup_ge f g
  obtain ⟨C,c,d,t⟩ := tau_witness (r:=2) (at_link_size h.sz (v:=v))
  obtain ⟨D,e,y,z⟩ := tau_witness (r:=3) ur
  have l := (paid_iff ur).mp (h.small _ pr)
  have pay : tau 3 F ≤ C.card + M.card + D.card :=
    tau_le (combine_cost h.sz m.1 c (fun _ j => d _ (mem_sdiff.mp j).1) e y)
  have bad := h.fail
  rw [max_nup n] at l
  rw [max_nup m,max_nup n]
  constructor <;> omega

theorem Bad.needs (h : Bad F) (low : LowTriples α) (p : v ∈ pts F) :
    8 ≤ nup (Link v F) ∧ 2 * nup (Link v F) + 1 ≤ tau 2 (Link v F) := by
  obtain ⟨M,m⟩ := pack_exists (Link v F)
  obtain ⟨a,b⟩ := h.at_point p m
  refine ⟨?_,by omega⟩
  by_contra! s
  have sz : Uniform 3 (Link v F) := at_link_size h.sz
  have := (paid_iff sz).mp (low _ sz (nup_bound.mpr (by omega)))
  omega

theorem Bad.high (h : Bad F) (low : LowTriples α) (p : v ∈ pts F)
    (small : tau 2 (Link v F) ≤ 19) :
    ∃ B, MaximalSize F B ∧ 8 ≤ (Link v B).card := by
  obtain ⟨M,m⟩ := pack_exists (Link v F)
  obtain ⟨N,n⟩ := pack_exists (Residue v F M)
  obtain ⟨a,b⟩ := h.at_point p m
  obtain ⟨f,g,s,k⟩ := glue_max m.1 n.1 m.2.1 n.2.1
  have e := (h.needs low p).1
  rw [max_nup m,max_nup n] at a b
  rw [max_nup m] at e
  refine ⟨_,⟨f,g,?_⟩,e.trans (card_le_card k)⟩
  intro X sub pk
  have := nup_ge sub pk
  omega

end Sauer.Links
