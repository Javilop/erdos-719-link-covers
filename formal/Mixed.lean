import WeakLinks

/- Theorem 3 and Corollary 4 from their two four-set inputs.
   The disjunction is inside the quantifier over connected subfamilies. -/
set_option autoImplicit false
open Finset Sauer.Small
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F G : Family α} {v : α} {r b w : ℕ}

def Mixed (r b w : ℕ) (F : Family α) : Prop :=
  ∀ X : Finset α, X.card + 3 = r →
    ∀ A : Family α, (∀ U ∈ A, (∀ x ∈ X, ∀ y ∈ U, x < y) ∧ X ∪ U ∈ F) →
      Connected A → Limited b A ∨ (pts A).card ≤ w

theorem Mixed.sub (h : Mixed r b w F) (sub : G ⊆ F) : Mixed r b w G := by
  intro X hx A ha
  exact h X hx A fun U u => ⟨(ha U u).1,sub (ha U u).2⟩

theorem Mixed.down (h : Mixed (r+1) b w F)
    (first : ∀ U ∈ F, ∀ u ∈ U, v ≤ u) : Mixed r b w (Link v F) := by
  intro X hx A ha con
  by_cases nx : v ∈ X
  · left
    intro M sub _
    have e : M = ∅ := eq_empty_iff_forall_notMem.mpr fun U u =>
      (at_link.mp (ha U (sub u)).2).1 (mem_union_left _ nx)
    simp [e]
  apply h (insert v X) (by rw [card_insert_of_notMem nx]; omega) A _ con
  intro U u
  obtain ⟨lt,hit⟩ := ha U u
  obtain ⟨out,mem⟩ := at_link.mp hit
  refine ⟨?_,by rwa [insert_union]⟩
  intro x xx y yy
  rcases mem_insert.mp xx with rfl|xX
  · have hy : y ∈ X ∪ U := mem_union_right _ yy
    exact lt_of_le_of_ne (first _ mem y (mem_insert_of_mem hy)) (by
      intro eq; apply out; rw [eq]; exact hy)
  exact lt _ xX _ yy

theorem Mixed.by_order (bound : (pts F).card + 3 ≤ r + w) : Mixed r b w F := by
  intro X hx A ha _
  right
  rcases A.eq_empty_or_nonempty with nil | ⟨V,vV⟩
  · simp [nil,pts]
  have sub : X ∪ pts A ⊆ pts F := by
    intro x h
    rcases mem_union.mp h with xX|xA
    · exact point_iff.mpr ⟨_,(ha _ vV).2,mem_union_left _ xX⟩
    obtain ⟨U,u,xu⟩ := point_iff.mp xA
    exact point_iff.mpr ⟨_,(ha _ u).2,mem_union_right _ xu⟩
  have dis : Disjoint X (pts A) := by
    apply disjoint_left.mpr
    intro x xX h
    obtain ⟨U,u,xu⟩ := point_iff.mp h
    exact lt_irrefl x ((ha _ u).1 _ xX _ xu)
  have := card_le_card sub
  rw [card_union_of_disjoint dis] at this
  omega

theorem Mixed.by_packing (l : Limited b F) : Mixed r b w F := by
  intro X h A a c
  exact .inl (Local.of_small l X h A a c)

theorem by_components (sz : Uniform 4 F)
    (law : ∀ H ⊆ F, Connected H → Paid 3 H) : Paid 3 F := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases c : Connected F
    · exact law F (Subset.refl _) c
    unfold Connected at c
    obtain ⟨A,B,rfl,ha,hb,ab⟩ := not_not.mp c
    have sa : A ⊆ A ∪ B := subset_union_left
    have sb : B ⊆ A ∪ B := subset_union_right
    have card := card_union_of_disjoint ab.disjoint
    have posA := card_pos.mpr ha
    have posB := card_pos.mpr hb
    exact Paid.combine
      (ih A ⟨sa,by intro h; have := card_le_card h; omega⟩
        (fun U u => sz U (sa u)) (fun G g => law G (g.trans sa)))
      (ih B ⟨sb,by intro h; have := card_le_card h; omega⟩
        (fun U u => sz U (sb u)) (fun G g => law G (g.trans sb))) ab

theorem mixed_transfer (law : ∀ A : Family α, Uniform 4 A →
    (Limited b A ∨ (pts A).card ≤ w) → Paid 3 A)
    (hr : 3 ≤ r) (sz : Uniform (r+1) F) (cap : Mixed r b w F) : Paid r F := by
  induction r,hr using Nat.le_induction generalizing F with
  | base =>
    apply by_components sz
    intro A a c
    apply law A (fun U u => sz U (a u))
    apply cap ∅ (by simp) A _ c
    intro U u
    exact ⟨by simp, by simpa using a u⟩
  | succ r _ step =>
    induction F using Finset.strongInductionOn with
    | _ F ih =>
      rcases F.eq_empty_or_nonempty with h|⟨U,u⟩
      · subst F; exact paid_empty
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by rw [sz _ u]; omega)
      have ne : (pts F).Nonempty := ⟨x,point_iff.mpr ⟨U,u,hx⟩⟩
      let v := (pts F).min' ne
      have p : v ∈ pts F := min'_mem _ _
      have first : ∀ X ∈ F, ∀ y ∈ X, v ≤ y :=
        fun X hX y hy => min'_le (pts F) y (point_iff.mpr ⟨X,hX,hy⟩)
      obtain ⟨M,sub,pm,link⟩ :=
        step (F := Link v F) (at_link_size sz) (cap.down first)
      have less := proper_residue p M
      obtain ⟨N,rest,pn,res⟩ := ih _ less (fun X t => sz _ (less.1 t)) (cap.sub less.1)
      exact pack_glue (image_subset_iff.mpr fun X z => (at_link.mp (sub z)).2)
        (rest.trans less.1) (cone_apart sub rest) (cone_pack sub pm) pn
        (cone_cover sz sub link res)

variable {n : ℕ} {H : Family (Fin n)}

def Conclusion (H : Family (Fin n)) (r : ℕ) :=
  ∃ D : Finset (Finset (Fin n)), H.IsCompleteHypergraphDecomposition r D ∧
    D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1)

theorem corollary (law : ∀ A : Family (Fin n), Uniform 4 A →
    (Limited b A ∨ (pts A).card ≤ w) → Paid 3 A)
    (hr : 3 ≤ r) (h : H.IsUniform r) (cap : Mixed r b w (simplices H r)) :
    Conclusion H r := by
  obtain ⟨M,sub,p,C,cc,hit,ct⟩ :=
    mixed_transfer law hr (fun U hu => (simplex.mp hu).1) cap
  obtain ⟨D,hd,dt⟩ := partition_of_packing h sub p
  have := after_cover h cc hit
  exact ⟨D,hd,by omega⟩

theorem of_order (law : WeakTriples (Fin n) 10) (hr : 3 ≤ r) (hn : n ≤ r+8)
    (h : H.IsUniform r) : Conclusion H r := by
  refine corollary (b:=0) (w:=11) ?_ hr h (Mixed.by_order ?_)
  · rintro A u (e|s)
    · apply on_points law u
      rcases A.eq_empty_or_nonempty with nil | ⟨U,uU⟩
      · simp [nil,pts]
      have := e {U} (singleton_subset_iff.mpr uU) (by simp [Packed])
      simp at this
    exact on_points law u s
  · have e := card_le_univ (pts (simplices H r))
    rw [Fintype.card_fin] at e
    omega

end Sauer.Links
