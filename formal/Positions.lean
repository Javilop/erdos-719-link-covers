import Geometry
import Selection

/- Names for rows in contact with an uncovered four-set. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

variable {V R : Finset α}

def optionsFor (F M : Family α) (T : Finset α) : Menu α :=
  fun U P => Private M F U P ∧ ¬Touch T P

structure Place (F M : Family α) (T : Finset α) : Prop where
  m : MaximalSize F M
  sz : Uniform 4 F
  t : T ∈ F
  n : T ∉ M

variable [Inhabited α]

theorem Place.row (z : Place F M T) (u : U ∈ contacts M T) :
    Move T U (namePt T U) (namePt U T) := by
  obtain ⟨i,h⟩ := in_contact.mp u
  exact naming (by rw [z.sz _ z.t,z.sz _ (z.m.1 i)]) (fun e => z.n (e.symm ▸ i)) h.symm

theorem Place.names (z : Place F M T) (u : U ∈ contacts M T) (v : V ∈ contacts M T)
    (n : U ≠ V) : namePt T U ≠ namePt T V ∧ namePt U T ≠ namePt V T := by
  have bad : ¬Touch U V := fun t => n (z.m.2.1 U (in_contact.mp u).1 V (in_contact.mp v).1 t)
  exact ⟨fun h => bad ((z.row u).agree (z.row v) (.inl h)),
    fun h => bad ((z.row u).agree (z.row v) (.inr h))⟩

theorem Place.four (z : Place F M T) : (contacts M T).card ≤ 4 := by
  rw [←z.sz T z.t]
  apply card_le_card_of_injOn (namePt T) (fun _ x => (z.row x).fromU)
  intro U u V v e
  exact Classical.byContradiction fun n => (z.names u v n).1 e

theorem Place.shape (z : Place F M T) (u : U ∈ contacts M T)
    (p : optionsFor F M T U P) :
    Path2 T U P (namePt T U) (namePt U T) (namePt U P) (namePt P U) :=
  ⟨z.row u, naming (by rw [z.sz _ (z.m.1 (in_contact.mp u).1),z.sz _ p.1.mem])
    (fun e => p.1.out (e ▸ (in_contact.mp u).1)) p.1.hit,p.2⟩

theorem Place.adjacent (z : Place F M T) (u : U ∈ contacts M T)
    (p : optionsFor F M T U P) (q : optionsFor F M T U Q) :
    namePt U P = namePt U Q ∨ namePt P U = namePt Q U :=
  (z.shape u p).alt.share (z.shape u q).alt (p.1.meet z.m (in_contact.mp u).1 q.1)

theorem Place.other (z : Place F M T) (u : U ∈ contacts M T) (v : V ∈ contacts M T)
    (n : U ≠ V) (p : optionsFor F M T U P) :
    namePt P U = namePt V T → namePt U P ≠ namePt T V :=
  (z.shape u p).exclusive (z.row v) fun t => n (p.1.only V (in_contact.mp v).1 t).symm

theorem Place.conflict (z : Place F M T) (u : U ∈ contacts M T) (v : V ∈ contacts M T)
    (n : U ≠ V) (p : optionsFor F M T U P) (q : optionsFor F M T V Q) (t : Touch P Q) :
    Clash (namePt T U) (namePt U T) (namePt U P) (namePt P U)
      (namePt T V) (namePt V T) (namePt V Q) (namePt Q V) :=
  (z.shape u p).clash (z.shape v q) (fun g => n (p.1.only V (in_contact.mp v).1 g).symm)
    (fun g => n (q.1.only U (in_contact.mp u).1 g)) (z.names u v n).1 (z.names u v n).2 t

end Sauer.Links
