import FiniteGraph

/- Convert bounded graph checks to the two density estimates for expensive links. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

variable {A : Family V12}

theorem Dense.ordinary (d : Dense A) (graph : LinkGraphCheck) (cut : CutGraphCheck) :
    51 ≤ A.card ∧ ((pts A).card ≤ 11 → 53 ≤ A.card) := by
  obtain ⟨e,eleven,_⟩ := d.cuts graph cut
  have min := d.order.1
  constructor
  · have s : (∑ v ∈ pts A, 4*((pts (Link v A)).card + 1)) ≤
        ∑ v ∈ pts A, 3*(Link v A).card :=
      sum_le_sum fun _ p => (d.table graph p).2.1
    rw [←mul_sum,sum_add_distrib,sum_degrees d.sz,sum_const,smul_eq_mul,
      mul_one,←mul_sum,link_card_sum d.sz] at s
    omega
  intro small
  have s : (∑ v ∈ pts A, ((pts (Link v A)).card + 5)) ≤
      ∑ v ∈ pts A, (Link v A).card := by
    refine sum_le_sum ?_
    intro v p
    have := card_lt_card (link_strict p)
    exact (d.table graph p).2.2.1 (eleven (by omega) _ p) (by omega)
  rw [sum_add_distrib,sum_degrees d.sz,sum_const,smul_eq_mul,link_card_sum d.sz] at s
  omega

theorem Dense.large (d : Dense A) (graph : LinkGraphCheck) (cut : CutGraphCheck)
    (rich : ∀ v, Rich (Link v A)) : 65 ≤ A.card := by
  have fee := (d.cuts graph cut).2.2
  have s : (∑ v ∈ pts A, 2*(pts (Link v A)).card) ≤
      ∑ v ∈ pts A, ((Link v A).card + fullCost (shadow A) v) := by
    refine sum_le_sum ?_
    intro v p
    rw [fullCost,degree_eq]
    exact (d.table graph p).2.2.2 (rich v)
  rw [←mul_sum,sum_degrees d.sz,sum_add_distrib,link_card_sum d.sz] at s
  omega

theorem dense_sub (low : UpToNine V12) (sz : Uniform 3 A) (fail : ¬Paid 2 A) :
    ∃ B ⊆ A, Dense B := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ok : ∀ B ⊂ A, Paid 2 B
    · have big : 10 ≤ nup A := by
        by_contra! deny
        exact fail (low _ sz (nup_bound.mpr (by omega)))
      have no : 2 * nup A < tau 2 A := lt_of_not_ge (mt (paid_iff sz).mpr fail)
      refine ⟨A,Subset.refl _,sz,by omega,forbid sz no ?_⟩
      intro B s k
      exact ok _ ⟨s,fun v => k.not_ge (nup_mono v)⟩
    push Not at ok
    obtain ⟨B,h,w⟩ := ok
    obtain ⟨C,c,d⟩ := ih _ h (fun _ x => sz _ (h.1 x)) w
    exact ⟨C,c.trans h.1,d⟩

theorem Expensive.base (x : Expensive A) (low : UpToNine V12)
    (graph : LinkGraphCheck) (cut : CutGraphCheck) :
    nup A + 51 ≤ A.card ∧ ((pts A).card ≤ 11 → nup A + 53 ≤ A.card) := by
  obtain ⟨P,p⟩ := pack_exists A
  have sz : Uniform 3 (A \ P) := fun _ h => x.sz _ (mem_sdiff.mp h).1
  have no : ¬Paid 2 (A \ P) := by
    intro w
    have := (paid_iff sz).mp w
    have u : nup (A \ P) ≤ nup A := nup_mono sdiff_subset
    have := x.rem P p
    omega
  obtain ⟨B,b,d⟩ := dense_sub low sz no
  have vol := card_le_card b
  rw [card_sdiff_of_subset p.1,←max_nup p] at vol
  obtain ⟨z,k⟩ := d.ordinary graph cut
  constructor
  · omega
  intro small
  have := k ((card_le_card (pts_mono (b.trans sdiff_subset))).trans small)
  omega

theorem Expensive.extra (x : Expensive A) (low : UpToNine V12)
    (graph : LinkGraphCheck) (cut : CutGraphCheck) (ten : nup A = 10) : 65 ≤ A.card := by
  have t := x.high
  have h : 21 ≤ tau 2 A := by omega
  have d : Dense A := by
    refine ⟨x.sz,h,forbid x.sz t ?_⟩
    intro B s k
    exact low _ (fun _ b => x.sz _ (s b)) (nup_bound.mpr (by omega))
  apply d.large graph cut
  apply rich_of_ten x.sz low h ten
  intro P p
  have := x.rem P p
  omega


end Sauer.Links
