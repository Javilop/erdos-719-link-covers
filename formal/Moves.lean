import Divisions

/- Names for the omitted and added point in a one-point exchange. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

variable [Inhabited α]
variable {V R : Finset α} {x y z a b c d : α}

def namePt (U P : Finset α) :=
  if h : (U \ P).Nonempty then (U \ P).min' h else default

structure Move (U P : Finset α) (a b : α) : Prop where
  hit : Touch U P
  fromU : a ∈ U
  notP : a ∉ P
  intoP : b ∈ P
  notU : b ∉ U

theorem naming (e : U.card = P.card) (n : U ≠ P) (h : Touch U P) :
    Move U P (namePt U P) (namePt P U) := by
  have one : ∀ X Y : Finset α, X.card = Y.card → X ≠ Y → namePt X Y ∈ X ∧ namePt X Y ∉ Y := by
    intro X Y eq ne
    obtain ⟨y,hy,ny⟩ := vanish eq ne
    have non : (X \ Y).Nonempty := ⟨_,mem_sdiff.mpr ⟨hy,ny⟩⟩
    rw [namePt,dif_pos non]
    exact mem_sdiff.mp (min'_mem _ _)
  exact ⟨h,(one _ _ e n).1,(one _ _ e n).2,(one _ _ e.symm (Ne.symm n)).1,
    (one _ _ e.symm (Ne.symm n)).2⟩

omit [Inhabited α] in
theorem Move.rev (h : Move U P a b) : Move P U b a :=
  ⟨h.hit.symm,h.intoP,h.notU,h.fromU,h.notP⟩

omit [Inhabited α] in
theorem Move.mem (h : Move U P a b) : x ∈ P ↔ x = b ∨ (x ∈ U ∧ x ≠ a) := by
  constructor
  · intro j
    by_cases k : x ∈ U
    · exact .inr ⟨k,fun e => h.notP (e ▸ j)⟩
    exact .inl (h.hit.symm.unique j k h.intoP h.notU)
  rintro (rfl|⟨j,k⟩)
  · exact h.intoP
  exact h.hit.keep h.fromU h.notP j k

omit [Inhabited α] in
theorem Move.expand (h : Move U P a b) : P = insert b (U.erase a) := by
  ext x
  simp only [h.mem,mem_insert,mem_erase,and_comm]

omit [Inhabited α] in
theorem Move.share (h : Move U P a b) (g : Move U Q c d) (t : Touch P Q) :
    a = c ∨ b = d := by
  by_contra! diff
  have pc := h.hit.keep h.fromU h.notP g.fromU (Ne.symm diff.1)
  have no : b ∉ Q := fun j => (g.mem.mp j).elim diff.2 fun z => h.notU z.1
  have bc := t.unique h.intoP no pc g.notP
  exact h.notU (bc.symm ▸ g.fromU)

omit [Inhabited α] in
theorem Move.agree (h : Move U P a b) (g : Move U Q c d) (diff : a = c ∨ b = d) :
    Touch P Q := by
  have aux : ∀ {A B : Finset α} {i j k l : α}, Move U A i j → Move U B k l →
      (i = k ∨ j = l) → (A \ B).card ≤ 1 := by
    intro A B i j k l f m z
    rcases z with rfl|rfl
    · suffices A \ B ⊆ {j} from (card_le_card this).trans (by simp)
      intro x u
      obtain ⟨y,w⟩ := mem_sdiff.mp u
      exact mem_singleton.mpr ((f.mem.mp y).resolve_right (fun k => w (m.mem.mpr (.inr k))))
    suffices A \ B ⊆ {k} from (card_le_card this).trans (by simp)
    intro x u
    obtain ⟨y,w⟩ := mem_sdiff.mp u
    apply mem_singleton.mpr
    by_contra n
    exact w (m.mem.mpr ((f.mem.mp y).imp_right fun z => ⟨z.1,n⟩))
  exact ⟨aux h g diff,aux g h (diff.imp Eq.symm Eq.symm)⟩

omit [Inhabited α] in
theorem Move.equal (h : Move U P a b) (g : Move U Q c d) (e : a = c) (f : b = d) :
    P = Q := by rw [h.expand,g.expand,e,f]

end Sauer.Links
