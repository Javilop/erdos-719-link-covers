import Moves

/- Two successive exchanges. A conflict forces one of the two kinds in Section 11. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

variable {V : Finset α} {x y c x' y' c' v' z : α}

structure Path2 (T U P : Finset α) (x y c v : α) : Prop where
  row : Move T U x y
  alt : Move U P c v
  far : ¬Touch T P

theorem Path2.cross (g : Path2 T U P x y c v) : c ≠ y ∧ v ≠ x :=
  ⟨fun e => g.far (g.row.rev.agree g.alt (.inl e.symm)),
   fun e => g.far (g.row.rev.agree g.alt (.inr e.symm))⟩

theorem Path2.core (g : Path2 T U P x y c v) : c ∈ T ∧ c ≠ x :=
  (g.row.mem.mp g.alt.fromU).resolve_left g.cross.1

theorem Path2.tip (g : Path2 T U P x y c v) : v ∉ T ∧ v ≠ y :=
  ⟨fun h => g.alt.notU (g.row.mem.mpr (.inr ⟨h,g.cross.2⟩)),
    fun h => g.alt.notU (h.symm ▸ g.row.intoP)⟩

theorem Path2.out (g : Path2 T U P x y c v) (ext : z ∉ T) :
    z ∈ P ↔ z = y ∨ z = v := by
  constructor
  · intro j
    rcases g.alt.mem.mp j with e|⟨k,_⟩
    · exact .inr e
    exact .inl ((g.row.mem.mp k).resolve_right (fun k => ext k.1))
  rintro (rfl|rfl)
  · exact g.alt.mem.mpr (.inr ⟨g.row.intoP,Ne.symm g.cross.1⟩)
  exact g.alt.intoP

theorem Path2.into (g : Path2 T U P x y c v) (inside : z ∈ T) :
    z ∉ P ↔ z = x ∨ z = c := by
  constructor
  · intro no
    by_cases h : z = x
    · exact .inl h
    exact .inr (g.alt.hit.unique (g.row.hit.keep g.row.fromU g.row.notP inside h) no
      g.alt.fromU g.alt.notP)
  · rintro (rfl|rfl)
    · intro p
      exact (g.alt.mem.mp p).elim (Ne.symm g.cross.2) (fun u => g.row.notP u.1)
    exact g.alt.notP

theorem Path2.exclusive (g : Path2 T U P x y c v) (o : Move T V x' y')
    (pr : ¬Touch V P) (e : v = y') : c ≠ x' := by
  rintro rfl
  subst v
  apply pr
  constructor
  · suffices V \ P ⊆ {x} from (card_le_card this).trans (by simp)
    intro z h
    obtain ⟨j,k⟩ := mem_sdiff.mp h
    obtain b|⟨a,b⟩ := o.mem.mp j
    · exact (k (b.symm ▸ g.alt.intoP)).elim
    exact mem_singleton.mpr (((g.into a).mp k).resolve_right b)
  suffices P \ V ⊆ {y} from (card_le_card this).trans (by simp)
  intro z h
  obtain ⟨j,k⟩ := mem_sdiff.mp h
  by_cases a : z ∈ T
  · have eq := o.hit.unique a k o.fromU o.notP
    exact (g.alt.notP (eq ▸ j)).elim
  exact mem_singleton.mpr (((g.out a).mp j).resolve_right (fun e => k (e.symm ▸ o.intoP)))

def Clash (x y c v x' y' c' v' : α) :=
  (v = v' ∧ c = x' ∧ c' = x) ∨ (c = c' ∧ v = y' ∧ v' = y)

theorem Path2.clash (g : Path2 T U P x y c v) (f : Path2 T V Q x' y' c' v')
    (pr : ¬Touch V P) (qr : ¬Touch U Q) (hx : x ≠ x') (hy : y ≠ y')
    (t : Touch P Q) : Clash x y c v x' y' c' v' := by
  have typ := (g.out g.row.notU).mpr (.inl rfl)
  have ftx := (f.into f.row.fromU).mpr (.inl rfl)
  have no := g.exclusive f.row pr
  have no' := f.exclusive g.row qr
  by_cases e : v = y'
  · have xp : x' ∈ P := by
      by_contra h
      exact ((g.into f.row.fromU).mp h).elim (Ne.symm hx) (Ne.symm (no e))
    have yq := t.keep xp ftx typ (fun h => g.row.notU (h.symm ▸ f.row.fromU))
    have vy := ((f.out g.row.notU).mp yq).resolve_left hy
    have cp : c' ∉ P := fun h => f.core.2 (t.unique h f.alt.notP xp ftx)
    exact .inr ⟨(((g.into f.core.1).mp cp).resolve_left (no' vy.symm)).symm,e,vy.symm⟩
  have yq := (f.out f.row.notU).mpr (.inl rfl)
  have noP : y' ∉ P := fun h => ((g.out f.row.notU).mp h).elim (Ne.symm hy) (Ne.symm e)
  have xx : x ∉ Q := fun h => f.row.notU
    ((t.symm.unique h ((g.into g.row.fromU).mpr (.inl rfl)) yq noP) ▸ g.row.fromU)
  have eq := ((f.into g.row.fromU).mp xx).resolve_left hx
  have cf : c ∉ Q := fun h => f.row.notU ((t.symm.unique h g.alt.notP yq noP) ▸ g.core.1)
  have ec := ((f.into g.core.1).mp cf).resolve_right (fun h => g.core.2 (h.trans eq.symm))
  have vv := t.symm.keep yq noP f.alt.intoP f.tip.2
  exact .inl ⟨(((g.out f.tip.1).mp vv).resolve_left
    (fun h => no' h eq.symm)).symm,ec,eq.symm⟩

end Sauer.Links
