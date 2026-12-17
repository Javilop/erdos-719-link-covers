import Packing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Choose
set_option autoImplicit false
open Finset
namespace Sauer
variable {α : Type*} [DecidableEq α] {F M : Family α} {k : ℕ}
variable {U V T P : Finset α}

noncomputable def contacts (M : Family α) (T : Finset α) := by
  classical
  exact M.filter fun U => Touch U T

theorem in_contact : U ∈ contacts M T ↔ U ∈ M ∧ Touch U T := by
  classical
  exact mem_filter

theorem long_contact (hm : MaximalSize F M) (ht : T ∈ F) (hn : T ∉ M)
    (npr : ∀ U ∈ M, ¬ Private M F U T) :
    2 ≤ (contacts M T).card := by
  by_contra! h
  obtain ⟨U,hu,hut⟩ := hm.hit ht
  exact npr _ hu ⟨ht,hn,hut,fun V hv hvt =>
    card_le_one.mp (show (contacts M T).card ≤ 1 by omega)
      _ (in_contact.mpr ⟨hv,hvt⟩) _ (in_contact.mpr ⟨hu,hut⟩)⟩

def Pays (C : Family α) (U : Finset α) := ∃ E ∈ C, E ⊆ U

omit [DecidableEq α] in
theorem Pays.mono {C C' : Family α} (h : Pays C U) (s : C ⊆ C') : Pays C' U := by
  obtain ⟨E,hE,hEU⟩ := h
  exact ⟨E,s hE,hEU⟩


noncomputable def overlap (F M : Family α) : Family α := by
  classical
  exact (F \ M).filter fun T => ∀ U ∈ M, ¬Private M F U T

theorem mem_overlap : T ∈ overlap F M ↔
    T ∈ F ∧ T ∉ M ∧ ∀ U ∈ M, ¬Private M F U T := by
  classical
  simp only [overlap,mem_filter,mem_sdiff,and_assoc]

def Desired (F M : Family α) (k : ℕ) :=
  ∃ C : Family α, Uniform k C ∧ Covers F C ∧ C.card ≤ k * M.card
end Sauer
