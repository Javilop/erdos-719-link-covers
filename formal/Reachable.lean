import Repeated

/- Alternating paths expressed as sequences of exchanges. Repeated points are invariant. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

variable {V A : Finset α} {x y z : α} {W : Family α}

theorem multi_insert {i : α} {G : Family α} (ou : U ∉ G) (a : i ∈ U) (t : i ∈ pts G) :
    multiple (insert U G) i := by
  obtain ⟨V,v,p⟩ := point_iff.mp t
  exact ⟨U,mem_insert_self _ _,V,mem_insert_of_mem v,fun e => ou (e.symm ▸ v),a,p⟩

theorem multi_alt (U : Finset α) (p : multiple M z) :
    z ∈ pts (M.erase U) := by
  obtain ⟨V,v,W,w,n,e,g⟩ := p
  by_cases a : V = U
  · exact point_iff.mpr ⟨_,mem_erase.mpr ⟨by grind,w⟩,g⟩
  exact point_iff.mpr ⟨_,mem_erase.mpr ⟨a,v⟩,e⟩

theorem exchange_multi (out : x ∉ pts M)
    (k : Move U T y x) (no : ¬multiple M y) (m : multiple M z) :
    multiple (replace M U T) z := by
  by_cases a : z ∈ U
  · have ne : z ≠ y := fun e => no (e ▸ m)
    have t : T ∉ M.erase U := fun w => out (point_iff.mpr ⟨_,mem_of_mem_erase w,k.intoP⟩)
    exact multi_insert t (k.hit.keep k.fromU k.notP a ne) (multi_alt U m)
  obtain ⟨V,v,W,w,n,e,g⟩ := m
  have f : ∀ R ∈ M, z ∈ R → R ∈ replace M U T := fun R j l =>
    mem_insert_of_mem (mem_erase.mpr ⟨fun h => a (h ▸ l),j⟩)
  exact ⟨V,f _ v e,W,f _ w g,n,e,g⟩

theorem Shift.reversal (s : Shift F M U T x y) (b : Best F M) (sz : Uniform 3 F) :
    Shift F (replace M U T) T U y x ∧ replace (replace M U T) T U = M := by
  refine ⟨⟨(s.step b sz).2,mem_insert_self _ _,b.m.1 s.row,s.move.rev⟩,?_⟩
  have o : T ∉ M.erase U := fun w => (s.priv b sz).out (mem_of_mem_erase w)
  rw [replace,replace,erase_insert o,insert_erase s.row]

theorem Shift.preserve (s : Shift F M U T x y) (b : Best F M) (sz : Uniform 3 F) :
    multiple (replace M U T) z ↔ multiple M z := by
  have a := (s.step b sz).1
  obtain ⟨g,e⟩ := s.reversal b sz
  constructor
  · intro j
    have := exchange_multi g.out g.move (g.simple a sz) j
    rwa [e] at this
  exact exchange_multi s.out s.move (s.simple b sz)

inductive Reach (F M : Family α) : Family α → Prop
  | start : Reach F M M
  | next {L : Family α} {U T : Finset α} {x y : α} :
    Reach F M L → Shift F L U T x y → Reach F M (replace L U T)

theorem Reach.best (r : Reach F M W) (b : Best F M) (sz : Uniform 3 F) : Best F W := by
  induction r with
  | start => exact b
  | next _ s ih => exact (s.step ih sz).1

theorem Reach.multi (r : Reach F M W) (b : Best F M) (sz : Uniform 3 F) :
    multiple W z ↔ multiple M z := by
  induction r with
  | start => rfl
  | next k s ih => exact (s.preserve (k.best b sz) sz).trans ih

def loose (F M : Family α) (x : α) := ∃ W, Reach F M W ∧ x ∉ pts W

theorem not_loose (b : Best F M) (sz : Uniform 3 F) (zM : multiple M z) : ¬loose F M z := by
  rintro ⟨W,r,out⟩
  obtain ⟨U,u,_,_,_,a,_⟩ := (r.multi b sz).mpr zM
  exact out (point_iff.mpr ⟨_,u,a⟩)

theorem Reach.original (r : Reach F M W) (b : Best F M) (sz : Uniform 3 F)
    (mult : ∀ z ∈ A, multiple M z)
    (found : ∃ U ∈ W, A ⊆ U ∧ ∃ x ∈ U, loose F M x) :
    ∃ U ∈ M, A ⊆ U ∧ ∃ x ∈ U, loose F M x := by
  induction r with
  | start => exact found
  | @next L U T x y k s ih =>
    obtain ⟨V,v,a,t⟩ := found
    apply ih
    rcases mem_insert.mp v with rfl|e
    · have xx : x ∉ A := fun m => not_loose b sz (mult _ m) ⟨_,k,s.out⟩
      have incl : A ⊆ U := by
        intro z j
        exact s.move.hit.symm.keep s.move.intoP s.move.notU (a j) (fun d => xx (d ▸ j))
      exact ⟨_,s.row,incl,y,s.move.fromU,_,k.next s,(s.step (k.best b sz) sz).2⟩
    exact ⟨_,mem_of_mem_erase e,a,t⟩

end Sauer.Links
