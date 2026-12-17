import BestRows

/- Every point of a retained pair has multiplicity at least two. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

variable {V : Finset α} {x y z a : α}

omit [LinearOrder α] in
theorem multi_at (n : ¬multiple M z) (u : U ∈ M) (v : V ∈ M) (zu : z ∈ U) (zv : z ∈ V) :
    U = V := Classical.byContradiction fun d => n ⟨U,u,V,v,d,zu,zv⟩

theorem Shift.row_for (s : Shift F M U T x y) (b : Best F M) (sz : Uniform 3 F)
    (n : ¬multiple M z) (zt : z ∈ T) (zx : z ≠ x)
    (p : P ∈ F) (xp : x ∈ P) (zp : z ∈ P) :
    ∃ a, Shift F M U P x a := by
  obtain ⟨V,a,g⟩ := shift_exists b sz s.out p xp
  have zu := s.move.hit.symm.keep s.move.intoP s.move.notU zt zx
  have zv := g.move.hit.symm.keep g.move.intoP g.move.notU zp zx
  rw [multi_at n s.row g.row zu zv]
  exact ⟨_,g⟩

theorem Shift.both (s : Shift F M U T x y) (b : Best F M) (h : Failure F)
    (n : ¬multiple M z) (zt : z ∈ T) (zx : z ≠ x) :
    ∀ a ∈ T.erase x, ¬multiple M a := by
  obtain ⟨P,p,xp,zp,d⟩ := h.two_tips s.mem s.move.intoP zt
  obtain ⟨w,g⟩ := s.row_for b h.sz n zt zx p xp zp
  have wy : w ≠ y := fun e => d (g.move.equal s.move e rfl)
  have wt := s.move.hit.keep s.move.fromU s.move.notP g.move.fromU wy
  have wx : w ≠ x := fun e => g.move.notU (e ▸ g.move.fromU)
  have wz : w ≠ z := fun e => g.move.notP (e.symm ▸ zp)
  have eq : T.erase x = {w,z} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_erase.mpr ⟨wx,wt⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨zx,zt⟩))
    rw [card_erase_of_mem s.move.intoP,h.sz _ s.mem]
    simp [wz]
  rw [eq]
  intro a j
  rcases mem_insert.mp j with rfl|e
  · exact g.simple b h.sz
  rwa [mem_singleton.mp e]

theorem Shift.repeated (s : Shift F M U T x y) (b : Best F M) (h : Failure F)
    (i : z ∈ T) (o : z ≠ x) : multiple M z := by
  by_contra n
  have two := s.both b h n i o
  have xy : x ≠ y := fun e => s.move.notP (e ▸ s.move.intoP)
  apply h.one s.mem (A:=T.erase x) (B:={x,y})
  · rw [card_erase_of_mem s.move.intoP,h.sz _ s.mem]
  · simp [xy]
  intro P p k
  by_cases xp : x ∈ P
  · by_cases eq : T = P
    · subst P;exact .inl (erase_subset _ _)
    obtain ⟨a,u,r,l⟩ := k.common (k:=2) (h.sz _ s.mem)
    obtain ⟨w,wx⟩ := card_pos.mp (show 0 < (a.erase x).card by
      by_cases mm : x ∈ a
      · rw [card_erase_of_mem mm,u]; decide
      rw [erase_eq_of_notMem mm,u]; decide)
    obtain ⟨ne,wa⟩ := mem_erase.mp wx
    obtain ⟨d,g⟩ := s.row_for b h.sz (two w (mem_erase.mpr ⟨ne,r wa⟩))
      (r wa) ne p xp (l wa)
    have yd : y ≠ d := fun e => eq (s.move.equal g.move e rfl)
    exact .inr (insert_subset xp (singleton_subset_iff.mpr
      (g.move.hit.keep g.move.fromU g.move.notP s.move.fromU yd)))
  exact .inl (k.side s.move.intoP xp)

end Sauer.Links
