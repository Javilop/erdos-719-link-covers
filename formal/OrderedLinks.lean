import Divisions

/- Tracking the bound in ordered four-set links, including when components
   are separated by a deletion. -/
set_option autoImplicit false
open Finset
namespace Sauer.Small
variable {α : Type*} [LinearOrder α] {F G : Family α} {r b : ℕ} {v : α}

def Local (r b : ℕ) (F : Family α) : Prop :=
  ∀ X : Finset α, X.card + 3 = r →
    ∀ A : Family α, (∀ U ∈ A, (∀ x ∈ X, ∀ y ∈ U, x < y) ∧ X ∪ U ∈ F) →
      Connected A → Limited b A

def Link (v : α) (F : Family α) : Family α :=
  (F.filter fun U => v ∈ U).image (fun U => U.erase v)

theorem at_link {U : Finset α} :
    U ∈ Link v F ↔ v ∉ U ∧ insert v U ∈ F := by
  constructor
  · intro h
    obtain ⟨W,hw,rfl⟩ := mem_image.mp h
    obtain ⟨wf,vw⟩ := mem_filter.mp hw
    exact ⟨notMem_erase _ _, by rwa [insert_erase vw]⟩
  · rintro ⟨out,h⟩
    exact mem_image.mpr ⟨insert v U,mem_filter.mpr ⟨h,mem_insert_self _ _⟩,
      erase_insert out⟩

theorem at_link_size (sz : Uniform (r+1) F) : Uniform r (Link v F) := by
  intro U u
  obtain ⟨hv,hi⟩ := at_link.mp u
  have := sz _ hi
  rw [card_insert_of_notMem hv] at this
  omega

theorem Local.restrict (h : Local r b F) (sub : G ⊆ F) : Local r b G := by
  intro X hx A ha
  exact h X hx A fun U u => ⟨(ha U u).1,sub (ha U u).2⟩

theorem Local.base (h : Local 3 b F) (law : FourBound α b) (sz : Uniform 4 F) :
    Paid 3 F := by
  apply law.components sz
  intro A ha
  apply h ∅ (by simp)
  intro U u
  exact ⟨by simp, by simpa using ha u⟩

theorem Local.down (h : Local (r+1) b F)
    (first : ∀ U ∈ F, ∀ u ∈ U, v ≤ u) : Local r b (Link v F) := by
  intro X hx A ha con
  by_cases nx : v ∈ X
  · intro M sub _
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

theorem Local.of_small (h : Limited b F) : Local r b F := by
  intro X _ A ha _ M sub pk
  let f := fun U : Finset α => X ∪ U
  have miss : ∀ U ∈ M, ∀ u ∈ U, u ∉ X := by
    intro U u x xu xX
    exact lt_irrefl x ((ha U (sub u)).1 x xX x xu)
  have imp : ∀ U ∈ M, ∀ V ∈ M, Touch (f U) (f V) → U = V := by
    intro U u V v t
    apply pk _ u _ v
    constructor
    · refine le_trans (card_le_card ?_) t.1
      intro x hx
      obtain ⟨xu,xv⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_union_right _ xu,fun z =>
        (mem_union.mp z).elim (miss _ u _ xu) xv⟩
    · refine le_trans (card_le_card ?_) t.2
      intro x hx
      obtain ⟨xv,xu⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_union_right _ xv,fun z =>
        (mem_union.mp z).elim (miss _ v _ xv) xu⟩
  have inj : Set.InjOn f ↑M := by
    intro U u V v eq
    exact imp _ u _ v (by rw [eq];exact self_touch _)
  rw [← card_image_of_injOn inj]
  refine h _ (image_subset_iff.mpr fun U u => (ha U (sub u)).2) ?_
  intro S s T t touch
  obtain ⟨U,u,rfl⟩ := mem_image.mp s
  obtain ⟨V,v,rfl⟩ := mem_image.mp t
  exact congrArg f (imp _ u _ v touch)

end Sauer.Small
