import Base

/- Basic packing and face geometry. We use both orientations of a
   one-point difference so symmetry is available before uniformity. -/
set_option autoImplicit false
open Finset
namespace Sauer
variable {α : Type*} [DecidableEq α]

def Touch (A B : Finset α) : Prop :=
  (A \ B).card ≤ 1 ∧ (B \ A).card ≤ 1

variable {A B C U V P Q T : Finset α} {x y z : α} {k : ℕ}

theorem Touch.symm (h : Touch A B) : Touch B A := ⟨h.2, h.1⟩
theorem self_touch (A : Finset α) : Touch A A := by simp [Touch]

theorem Touch.unique (h : Touch A B) (hx : x ∈ A) (hn : x ∉ B)
    (hy : y ∈ A) (hm : y ∉ B) : x = y :=
  card_le_one.mp h.1 _ (mem_sdiff.mpr ⟨hx,hn⟩) _ (mem_sdiff.mpr ⟨hy,hm⟩)

theorem Touch.keep (h : Touch A B) (hx : x ∈ A) (hn : x ∉ B)
    (hy : y ∈ A) (hne : y ≠ x) : y ∈ B := by
  by_contra hm
  exact hne (h.unique hy hm hx hn)

theorem Touch.side (h : Touch A B) (hx : x ∈ A) (hn : x ∉ B) :
    A.erase x ⊆ B :=
  fun _ ha => h.keep hx hn (mem_erase.mp ha).2 (mem_erase.mp ha).1

theorem vanish (h : A.card = B.card) (hne : A ≠ B) : ∃ x ∈ A, x ∉ B := by
  by_contra! h'
  exact hne (eq_of_subset_of_card_le h' h.ge)

theorem touching_face (h : A.card = B.card) (hc : C.card + 1 = A.card)
    (ha : C ⊆ A) (hb : C ⊆ B) : Touch A B := by
  have hc' := card_le_card (subset_inter ha hb)
  have he := card_sdiff_add_card_inter A B
  have h' := card_sdiff_comm h
  constructor <;> omega

theorem Touch.common (h : Touch A B) (hc : A.card = k+1) :
    ∃ C : Finset α, C.card = k ∧ C ⊆ A ∧ C ⊆ B := by
  obtain ⟨C,hC,hc'⟩ := Finset.le_card_iff_exists_subset_card.mp
    (show k ≤ (A ∩ B).card by have h' := h.1; have := card_sdiff_add_card_inter A B; omega)
  exact ⟨C,hc',hC.trans inter_subset_left,hC.trans inter_subset_right⟩

abbrev Family (α : Type*) := Finset (Finset α)

def Uniform (k : ℕ) (F : Family α) := ∀ U ∈ F, U.card = k
def Packed (M : Family α) := ∀ U ∈ M, ∀ V ∈ M, Touch U V → U = V
def MaximalSize (F M : Family α) :=
  M ⊆ F ∧ Packed M ∧ ∀ N ⊆ F, Packed N → N.card ≤ M.card
def Covers (F C : Family α) := ∀ U ∈ F, ∃ A ∈ C, A ⊆ U

variable {F M N : Family α}

theorem pack_exists (F : Family α) : ∃ M, MaximalSize F M := by
  classical
  let L := F.powerset.filter Packed
  have hn : L.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Packed]⟩⟩
  obtain ⟨M,hM,ht⟩ := exists_max_image L Finset.card hn
  obtain ⟨h1,h2⟩ := mem_filter.mp hM
  exact ⟨M,mem_powerset.mp h1,h2,fun N hN hP =>
    ht _ (mem_filter.mpr ⟨mem_powerset.mpr hN,hP⟩)⟩

theorem Packed.add (h : Packed M) (hU : ∀ V ∈ M, ¬ Touch V U) :
    Packed (insert U M) := by
  intro X hx Y hy ht
  rcases mem_insert.mp hx with hx'|hx' <;> rcases mem_insert.mp hy with hy'|hy'
  · exact hx'.trans hy'.symm
  · subst X; exact False.elim (hU Y hy' ht.symm)
  · subst Y; exact False.elim (hU X hx' ht)
  · exact h _ hx' _ hy' ht

theorem MaximalSize.hit (h : MaximalSize F M) (ht : T ∈ F) :
    ∃ U ∈ M, Touch U T := by
  by_contra! ho
  have hn : T ∉ M := fun ht' => ho T ht' (self_touch _)
  have sz := h.2.2 _ (insert_subset ht h.1) (h.2.1.add ho)
  rw [card_insert_of_notMem hn] at sz
  omega

structure Private (M : Family α) (F : Family α) (U P : Finset α) : Prop where
  mem : P ∈ F
  out : P ∉ M
  hit : Touch U P
  only : ∀ V ∈ M, Touch V P → V = U

theorem Private.eq (h : Private M F U P) (hu : U ∈ M) (hh : Private M F V P) :
    U = V := hh.only _ hu h.hit

theorem Private.clear (h : Private M F U P) (V : Finset α) (hv : V ∈ M.erase U) :
    ¬ Touch V P := fun t => (mem_erase.mp hv).1 (h.only _ (mem_erase.mp hv).2 t)

theorem Private.meet (h : Private M F U P) (hm : MaximalSize F M)
    (hu : U ∈ M) (hq : Private M F U Q) : Touch P Q := by
  by_contra hne
  have hm' : Packed (M.erase U) :=
    fun _ hv _ hw => hm.2.1 _ (mem_of_mem_erase hv) _ (mem_of_mem_erase hw)
  have hp := hm'.add h.clear
  have hh : Packed (insert Q (insert P (M.erase U))) := by
    refine hp.add ?_
    intro V hv
    rcases mem_insert.mp hv with h'|h'
    · subst V; exact hne
    · exact hq.clear _ h'
  have sub : M.erase U ⊆ F := (erase_subset _ _).trans hm.1
  have hle := hm.2.2 _ (insert_subset hq.mem (insert_subset h.mem sub)) hh
  have pn : P ∉ M.erase U := fun t => h.out (mem_of_mem_erase t)
  have qn : Q ∉ insert P (M.erase U) := by
    intro ht
    rcases mem_insert.mp ht with t|t
    · subst Q; exact hne (self_touch _)
    · exact hq.out (mem_of_mem_erase t)
  rw [card_insert_of_notMem qn,card_insert_of_notMem pn,card_erase_of_mem hu] at hle
  omega

noncomputable def marks (M F : Family α) (U : Finset α) : Finset α := by
  classical
  exact U.filter (fun x => ∃ P, Private M F U P ∧ x ∉ P)

theorem marked : x ∈ marks M F U ↔ x ∈ U ∧ ∃ P, Private M F U P ∧ x ∉ P := by
  classical
  exact mem_filter

theorem mark_sub : marks M F U ⊆ U := fun _ h => (marked.mp h).1

theorem Private.share (h : Private M F U P) (hm : MaximalSize F M)
    (hu : U ∈ M) (hq : Private M F U Q)
    (hx : x ∈ U) (hp : x ∉ P) (hq' : x ∈ Q) (hz : z ∈ Q) (hz' : z ∉ U) :
    z ∈ P :=
  (hq.meet hm hu h).keep hq' hp hz (fun eq => hz' (eq.symm ▸ hx))

theorem Private.unique (h : Private M F U P) (hm : MaximalSize F M)
    (hu : U ∈ M) (hq : Private M F U Q) (hf : Uniform k F)
    (hd : 2 ≤ (marks M F U).card)
    (hx : x ∈ U) (hp : x ∉ P) (hqx : x ∉ Q) : P = Q := by
  have h2 := card_erase_of_mem (show x ∈ marks M F U from marked.mpr ⟨hx,P,h,hp⟩)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((marks M F U).erase x).card by omega)
  obtain ⟨hne,hy'⟩ := mem_erase.mp hy
  obtain ⟨hyU,R,hr,hyR⟩ := marked.mp hy'
  have hxR := hr.hit.keep hyU hyR hx (Ne.symm hne)
  have hyP := h.hit.keep hx hp hyU hne
  apply eq_of_subset_of_card_le _ (by rw [hf _ hq.mem,hf _ h.mem])
  intro z hz
  by_cases hzU : z ∈ U
  · exact hq.hit.keep hx hqx hzU (fun e => hp (e ▸ hz))
  have hzR := hr.share hm hu h hyU hyR hyP hz hzU
  exact hq.share hm hu hr hx hqx hxR hzR hzU
end Sauer
