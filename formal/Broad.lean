import Buy

/- A book with at most one missing private tip has an isolated base. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

def fat (F M : Family α) (U : Finset α) : ℕ :=
  if book F M U = 1 ∧ (pts F).card ≤ (alts F M U).card + 5 then 1 else 0

def discount (v : α) (F M : Family α) : Family α :=
  (Link v M).filter (fun X => fat F M (insert v X) = 1 ∧ v ∈ marks M F (insert v X))

theorem discount_sub : discount v F M ⊆ Link v M := filter_subset _ _

theorem fat_info (f : fat F M U = 1) :
    3 ≤ (alts F M U).card ∧ (marks M F U).card ≤ 1 ∧
    (pts F).card ≤ (alts F M U).card + 5 := by
  simp [fat,book] at f
  exact f

theorem broad (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M)
    (f : fat F M U = 1) (ma : v ∈ marks M F U) (x : T ∈ M) (ne : T ≠ U)
    (C : Finset α) (h : C.card = 2) (a : C ⊆ U.erase v) (t : C ⊆ T) : False := by
  have vu := mark_sub ma
  have uu := sz _ (m.1 u)
  have tt := sz _ (m.1 x)
  obtain ⟨_,few,many⟩ := fat_info f
  let : Nonempty α := ⟨v⟩
  have ex : ∀ P ∈ alts F M U, ∃ y ∈ pts F \ (T ∪ U), P = insert y (U.erase v) := by
    intro P p
    have d := is_alt.mp p
    obtain ⟨y,yp,yu,e⟩ := spine m sz u few v ma d
    have yt : y ∉ T := by
      intro yt
      apply ne
      apply d.only _ x
      have yc : y ∉ C := fun z => yu (mem_of_mem_erase (a z))
      apply touching_face (C:=insert y C) (tt.trans (sz _ d.mem).symm)
      · rw [card_insert_of_notMem yc,h,tt]
      · exact insert_subset yt t
      rw [e]
      exact insert_subset_insert _ a
    exact ⟨y,mem_sdiff.mpr ⟨point_iff.mpr ⟨_,d.mem,yp⟩,
      fun z => (mem_union.mp z).elim yt yu⟩,e⟩
  choose! g gg e using ex
  have ub : (alts F M U).card ≤ (pts F \ (T ∪ U)).card := by
    apply card_le_card_of_injOn g (fun _ z => gg _ z)
    intro P p Q q eq
    rw [e P p,e Q q,eq]
  have sub : T ∪ U ⊆ pts F := union_subset
    (fun _ h => point_iff.mpr ⟨_,m.1 x,h⟩) (fun _ h => point_iff.mpr ⟨_,m.1 u,h⟩)
  have bound := card_le_card sub
  rw [card_sdiff_of_subset sub] at ub
  have meet := card_union_add_card_inter T U
  have diff := card_sdiff_add_card_inter T U
  have rev := card_sdiff_comm (tt.trans uu.symm)
  exact ne (m.2.1 _ x _ u ⟨by omega,by omega⟩)

theorem stacked [Inhabited α] (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M)
    (f : fat F M U = 1) (ma : v ∈ marks M F U)
    (z : Place F M T) (r : U ∈ contacts M T) (tip : v ∈ T) : Safe F M T U := by
  obtain ⟨many,few,_⟩ := fat_info f
  have au := mark_sub ma
  have h := (z.row r).rev
  have na : namePt U T ≠ v := fun e => h.notP (e.symm ▸ tip)
  let R := insert (namePt T U) (U.erase v)
  have ok : ∀ Q ∈ (alts F M U).erase R, optionsFor F M T U Q := by
    intro Q q
    obtain ⟨out,b⟩ := mem_erase.mp q
    have d := is_alt.mp b
    have aq : v ∉ Q := by
      obtain ⟨x,mx,n,_⟩ := private_swap m sz u d
      rwa [←card_le_one.mp few x mx v ma]
    obtain ⟨w,g⟩ := private_form m sz u d au aq
    refine ⟨d,fun j => out ?_⟩
    rw [g.expand,←(h.share g j).resolve_left na]
  obtain ⟨Q,q,B,b,n⟩ := one_lt_card.mp
    (show 1 < ((alts F M U).erase R).card by
      by_cases t : R ∈ alts F M U
      · rw [card_erase_of_mem t];omega
      rw [erase_eq_of_notMem t];omega)
  exact .inl ⟨Q,B,ok _ q,ok _ b,n⟩


end Sauer.Links
