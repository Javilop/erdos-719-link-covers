import Rename
import Mixed

/- Move the triple hypotheses to fixed finite ground sets. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α β : Type*} [LinearOrder α] [LinearOrder β]
variable {H : Family α} {R C : Family β} {f : α → β} {q p : ℕ}

theorem inside_pts : Inside (pts H) H :=
  fun U u _ z => point_iff.mpr ⟨U,u,z⟩

theorem assign (hq : 0 < q) (cap : (pts H).card ≤ q) :
    ∃ f : α → Fin q, Good f (pts H) := by
  let S := pts H
  let code := fun x : α => if hx : x ∈ S then
      (⟨(S.equivFin ⟨x,hx⟩).val,lt_of_lt_of_le (S.equivFin ⟨x,hx⟩).isLt cap⟩ : Fin q)
    else ⟨0,hq⟩
  refine ⟨code,?_⟩
  intro x hx y hy e
  have a : x ∈ S := hx
  have b : y ∈ S := hy
  have z : S.equivFin ⟨x,a⟩ = S.equivFin ⟨y,b⟩ :=
    Fin.ext (by simpa only [code,dif_pos a,dif_pos b] using congrArg Fin.val e)
  exact congrArg Subtype.val (S.equivFin.injective z)

def orig (f : α → β) (H : Family α) (R : Family β) : Family α :=
  H.filter fun W => W.image f ∈ R

theorem from_renamed (g : Good f (pts H)) (sub : R ⊆ ren f H) (pack : Packed R) :
    orig f H R ⊆ H ∧ Packed (orig f H R) ∧ (orig f H R).card = R.card := by
  have within : orig f H R ⊆ H := filter_subset _ _
  refine ⟨within,?_,?_⟩
  · intro U u V v t
    obtain ⟨ha,hb⟩ := mem_filter.mp u
    obtain ⟨hc,hd⟩ := mem_filter.mp v
    have cu := inside_pts _ ha
    have cv := inside_pts _ hc
    exact g.row_eq cu cv (pack _ hb _ hd ((g.contacts cu cv).mpr t))
  · have eq : ren f (orig f H R) = R := by
      ext Y
      constructor
      · intro t
        obtain ⟨W,w,rfl⟩ := mem_image.mp t
        exact (mem_filter.mp w).2
      · intro t
        obtain ⟨W,w,rfl⟩ := mem_image.mp (sub t)
        exact mem_image_of_mem _ (mem_filter.mpr ⟨w,t⟩)
    rw [← g.row_count (M := orig f H R) (fun W w => inside_pts _ (within w)), eq]

theorem on_renamed (g : Good f (pts H)) (l : Limited p H) : Limited p (ren f H) := by
  intro R sub pk
  obtain ⟨inc,opk,h⟩ := from_renamed g sub pk
  rw [← h]
  exact l _ inc opk

theorem pull_cover (g : Good f (pts H)) (u : Uniform q C)
    (K : Family α) (sub : K ⊆ H)
    (cov : ∀ U ∈ K, Pays C (U.image f)) :
    ∃ D : Family α, Uniform q D ∧ Covers K D ∧ D.card ≤ C.card := by
  classical
  let S := pts H
  let real := C.filter fun X => X ⊆ S.image f
  refine ⟨real.image (takeBack f S),?_,?_,card_image_le.trans (card_filter_le _ _)⟩
  · intro V v
    obtain ⟨X,x,rfl⟩ := mem_image.mp v
    obtain ⟨cx,xs⟩ := mem_filter.mp x
    have back : takeBack f S X ⊆ S := filter_subset _ _
    rw [← g.size back, take_image xs,u _ cx]
  · intro U h
    obtain ⟨X,x,le⟩ := cov U h
    have small : U ⊆ S := inside_pts _ (sub h)
    have use : X ⊆ S.image f := le.trans (image_mono f small)
    refine ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨x,use⟩),?_⟩
    exact g.lift_subset (filter_subset _ _) small (by rwa [take_image use])

def TenCheck : Prop :=
  ∀ H : Family (Fin 10), Uniform 3 H → Allowance 2 H

theorem ten_transfer (check : TenCheck) : WeakTriples α 10 := by
  intro F sz cap
  obtain ⟨f,g⟩ := assign (by decide : 0 < 10) cap
  obtain ⟨P,sub,pm,C,u,h,s⟩ := check (ren f F) (g.uniform inside_pts sz)
  obtain ⟨i,pk,ct⟩ := from_renamed g sub pm
  let M := orig f F P
  have use : ∀ X ∈ F \ M, Pays C (X.image f) := by
    intro X x
    obtain ⟨hx,o⟩ := mem_sdiff.mp x
    exact h _ (mem_sdiff.mpr ⟨mem_image_of_mem (image f) hx,
      fun z => o (mem_filter.mpr ⟨hx,z⟩)⟩)
  obtain ⟨D,d,c,ds⟩ := pull_cover g u _ sdiff_subset use
  exact ⟨_,i,pk,D,d,c,ds.trans (by rwa [ct])⟩

theorem paid_transfer (g : Good f (pts H)) (bound : Paid p (ren f H)) :
    Paid p H := by
  obtain ⟨P,sub,pk,C,u,h,s⟩ := bound
  obtain ⟨i,opk,e⟩ := from_renamed g sub pk
  obtain ⟨D,d,c,ds⟩ := pull_cover g u H (Subset.refl _) fun X x =>
    h _ (mem_image_of_mem (image f) x)
  exact ⟨_,i,opk,D,d,c,ds.trans (by rwa [e])⟩

theorem erdos_719_at_most_eight_extra (check : TenCheck)
    {r n : ℕ} (hr : 3 ≤ r) (hn : n ≤ r+8)
    {G : Family (Fin n)} (h : G.IsUniform r) :
    ∃ D : Finset (Finset (Fin n)), G.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) :=
  of_order (ten_transfer check) hr hn h

end Sauer.Links
