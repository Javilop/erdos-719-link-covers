import Minimal
import Moves

/- An exchange inserting an unused point has to remove a point of multiplicity one. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

structure Best (F M : Family α) : Prop where
  m : MaximalSize F M
  top : ∀ L, MaximalSize F L → (pts L).card ≤ (pts M).card

theorem best_exists (F : Family α) : ∃ M, Best F M := by
  classical
  let S := F.powerset.filter (MaximalSize F)
  obtain ⟨M,m⟩ := pack_exists F
  have t : S.Nonempty := ⟨M,mem_filter.mpr ⟨mem_powerset.mpr m.1,m⟩⟩
  obtain ⟨N,n,w⟩ := exists_max_image S (fun L => (pts L).card) t
  exact ⟨N,(mem_filter.mp n).2,fun K pk => w K (mem_filter.mpr ⟨mem_powerset.mpr pk.1,pk⟩)⟩

def replace (M : Family α) (U T : Finset α) := insert T (M.erase U)

variable {x y z : α} {V : Finset α}

structure Shift (F M : Family α) (U T : Finset α) (x y : α) : Prop where
  out : x ∉ pts M
  row : U ∈ M
  mem : T ∈ F
  move : Move U T y x

theorem shift_exists (b : Best F M) (sz : Uniform 3 F) (out : x ∉ pts M)
    (t : T ∈ F) (xt : x ∈ T) : ∃ U y, Shift F M U T x y := by
  obtain ⟨U,u,k⟩ := b.m.hit t
  have xu : x ∉ U := fun e => out (point_iff.mpr ⟨_,u,e⟩)
  obtain ⟨y,yu,yt⟩ := vanish (by rw [sz _ (b.m.1 u),sz _ t])
    (show U ≠ T from fun e => xu (e.symm ▸ xt))
  exact ⟨U,y,out,u,t,k,yu,yt,xt,xu⟩

theorem Shift.priv (s : Shift F M U T x y) (b : Best F M) (sz : Uniform 3 F) :
    Private M F U T := by
  refine ⟨s.mem,fun h => s.out (point_iff.mpr ⟨_,h,s.move.intoP⟩),s.move.hit,?_⟩
  intro V v t
  have xv : x ∉ V := fun e => s.out (point_iff.mpr ⟨_,v,e⟩)
  exact b.m.2.1 V v U s.row (touching_face (C:=T.erase x)
    (by rw [sz _ (b.m.1 v),sz _ (b.m.1 s.row)])
    (by rw [card_erase_of_mem s.move.intoP,sz _ s.mem,sz _ (b.m.1 v)])
    (t.symm.side s.move.intoP xv) (s.move.hit.symm.side s.move.intoP s.move.notU))

theorem Shift.exchange (s : Shift F M U T x y) (b : Best F M) (sz : Uniform 3 F) :
    MaximalSize F (replace M U T) := by
  have p := s.priv b sz
  have old : Packed (M.erase U) :=
    fun _ i _ j => b.m.2.1 _ (mem_of_mem_erase i) _ (mem_of_mem_erase j)
  refine ⟨insert_subset s.mem ((erase_subset _ _).trans b.m.1),old.add p.clear,?_⟩
  intro N n pn
  have z : T ∉ M.erase U := fun t => p.out (mem_of_mem_erase t)
  have := b.m.2.2 _ n pn
  rw [replace,card_insert_of_notMem z,card_erase_of_mem s.row]
  omega

theorem Shift.gains (s : Shift F M U T x y) :
    insert x (pts M) ⊆ insert y (pts (replace M U T)) := by
  intro z a
  have tip : T ∈ replace M U T := mem_insert_self _ _
  rcases mem_insert.mp a with e|e
  · subst z; exact mem_insert_of_mem (point_iff.mpr ⟨_,tip,s.move.intoP⟩)
  obtain ⟨V,v,i⟩ := point_iff.mp e
  by_cases f : V = U
  · subst V
    by_cases g : z = y
    · exact mem_insert.mpr (.inl g)
    exact mem_insert_of_mem (point_iff.mpr
      ⟨_,tip,s.move.hit.keep s.move.fromU s.move.notP i g⟩)
  exact mem_insert_of_mem (point_iff.mpr
    ⟨V,mem_insert_of_mem (mem_erase.mpr ⟨f,v⟩),i⟩)

theorem Shift.step (s : Shift F M U T x y) (b : Best F M) (sz : Uniform 3 F) :
    Best F (replace M U T) ∧ y ∉ pts (replace M U T) := by
  have m := s.exchange b sz
  have c := card_le_card s.gains
  rw [card_insert_of_notMem s.out] at c
  have g := b.top _ m
  have k := card_insert_le y (pts (replace M U T))
  refine ⟨⟨m,fun L l => (b.top _ l).trans (by omega)⟩,?_⟩
  intro j
  rw [insert_eq_of_mem j] at c
  omega

def multiple (M : Family α) (x : α) := ∃ U ∈ M, ∃ V ∈ M, U ≠ V ∧ x ∈ U ∧ x ∈ V

theorem Shift.simple (s : Shift F M U T x y) (b : Best F M) (sz : Uniform 3 F) :
    ¬ multiple M y := by
  have one : ∀ V ∈ M, y ∈ V → V = U := by
    intro V v yv
    by_contra e
    exact (s.step b sz).2 (point_iff.mpr ⟨V,mem_insert_of_mem (mem_erase.mpr ⟨e,v⟩),yv⟩)
  rintro ⟨V,v,W,w,n,i,j⟩
  exact n ((one _ v i).trans (one _ w j).symm)

end Sauer.Links
