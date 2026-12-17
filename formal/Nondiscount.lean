import Broad

/- Supplement, Section 5. Retain all but the discounted projections. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

def full (v : α) (F M : Family α) := Link v M \ discount v F M

theorem nondiscount (m : MaximalSize F M) (sz : Uniform 4 F)
    (t : T ∈ Link v F) (out : T ∉ discount v F M) (hit : T ∉ arrive v F M) :
    ∃ U ∈ full v F M, Touch U T := by
  by_contra! no
  have cheap : ∀ X ∈ Link v M, Touch X T → X ∈ discount v F M :=
    fun X x h => Classical.byContradiction fun a => no _ (mem_sdiff.mpr ⟨x,a⟩) h
  obtain ⟨ot,it⟩ := at_link.mp t
  have free : insert v T ∉ M :=
    fun e => out (cheap _ (at_link.mpr ⟨ot,e⟩) (self_touch _))
  have z : Place F M (insert v T) := ⟨m,sz,it,free⟩
  let : Inhabited α := ⟨v⟩
  have some : ∃ X ∈ Link v M, Touch X T := by
    by_contra! none
    exact hit (arrives.mpr ⟨t,none⟩)
  obtain ⟨X,x,q⟩ := some
  obtain ⟨_,f,ma⟩ := mem_filter.mp (cheap _ x q)
  obtain ⟨ox,ix⟩ := at_link.mp x
  have through : ∀ R ∈ M, Touch R (insert v T) → v ∈ R := by
    intro R r h
    by_contra vr
    have le : T ⊆ R := by
      simpa only [erase_insert ot] using h.symm.side (mem_insert_self _ _) vr
    have sx : X.card = 2+1 := at_link_size sz _ (link_sub m.1 x)
    obtain ⟨D,c,d,g⟩ := q.common sx
    have diff : R ≠ insert v X := fun e => vr (e.symm ▸ mem_insert_self _ _)
    exact broad m sz ix f ma r diff D c (by rwa [erase_insert ox]) (g.trans le)
  apply z.augment
  intro U r
  obtain ⟨u,h⟩ := in_contact.mp r
  have vu := through _ u h
  have y : U.erase v ∈ Link v M := at_link.mpr ⟨notMem_erase v U,by rwa [insert_erase vu]⟩
  have eq := lower_touch (by rwa [insert_erase vu]) (notMem_erase v U) ot
  obtain ⟨_,a,b⟩ := mem_filter.mp (cheap _ y eq)
  rw [insert_erase vu] at a b
  exact stacked m sz u a b z r (mem_insert_self _ _)

end Sauer.Links
