import Cones

/- Theorem 2 and Corollary 3 as implications of the four-set bound.
   The parameter b stands for a bound on the packing number in a component. -/
set_option autoImplicit false
open Finset
namespace Sauer.Small
variable {α : Type*} [LinearOrder α] {F : Family α} {r b : ℕ}

theorem paid_empty : Paid r (∅ : Family α) := by
  refine ⟨∅,empty_subset _,?_,∅,?_,?_,?_⟩ <;> simp [Packed,Uniform,Covers]

theorem pass_link
    (step : ∀ G : Family α, Uniform (r+1) G → Local r b G → Paid r G)
    (sz : Uniform (r+2) F) (cap : Local (r+1) b F) : Paid (r+1) F := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with h|⟨U,u⟩
    · subst F; exact paid_empty
    have hu : U.Nonempty := card_pos.mp (by rw [sz _ u]; omega)
    let W := F.biUnion id
    have nonempty : W.Nonempty := by
      obtain ⟨x,hx⟩ := hu
      exact ⟨x,mem_biUnion.mpr ⟨U,u,hx⟩⟩
    let v := W.min' nonempty
    have first : ∀ X ∈ F, ∀ x ∈ X, v ≤ x :=
      fun X hX x hx => min'_le W x (mem_biUnion.mpr ⟨X,hX,hx⟩)
    obtain ⟨M,sub,pm,link⟩ :=
      step (Link v F) (at_link_size sz) (cap.down first)
    have less : Residue v F M ⊂ F := by
      refine ⟨fun _ h => (at_residue.mp h).1,?_⟩
      intro incl
      obtain ⟨X,x,h⟩ := mem_biUnion.mp (min'_mem W nonempty)
      exact (at_residue.mp (incl x)).2.1 h
    obtain ⟨N,rest,pn,res⟩ := ih _ less (fun X x => sz _ (less.1 x)) (cap.restrict less.1)
    exact pack_glue (image_subset_iff.mpr fun X x => (at_link.mp (sub x)).2)
      (rest.trans less.1) (cone_apart sub rest) (cone_pack sub pm) pn
      (cone_cover sz sub link res)

theorem ordered_transfer (law : FourBound α b) (hr : 3 ≤ r)
    (sz : Uniform (r+1) F) (cap : Local r b F) : Paid r F := by
  induction r,hr using Nat.le_induction generalizing F with
  | base => exact cap.base law sz
  | succ r _ ih => exact pass_link (fun _ => ih) sz cap

variable {n : ℕ} {H : Family (Fin n)}

theorem erdos_719_local (law : FourBound (Fin n) b) (hr : 3 ≤ r)
    (h : H.IsUniform r) (cap : Local r b (simplices H r)) :
    ∃ D : Finset (Finset (Fin n)), H.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) := by
  obtain ⟨M,sub,p,C,cc,hit,ct⟩ :=
    ordered_transfer law hr (fun U hu => (simplex.mp hu).1) cap
  obtain ⟨D,hd,dt⟩ := partition_of_packing h sub p
  have := after_cover h cc hit
  exact ⟨D,hd,by omega⟩

theorem erdos_719_eight (law : FourBound (Fin n) 8) (hr : 3 ≤ r)
    (h : H.IsUniform r)
    (cap : ∀ M ⊆ simplices H r, Packed M → M.card ≤ 8) :
    ∃ D : Finset (Finset (Fin n)), H.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) :=
  erdos_719_local law hr h (Local.of_small (b := 8) cap)

end Sauer.Small
