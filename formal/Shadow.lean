import Bisect
import Ceiling

/- The used pairs of a triple family, their degrees and the cost of any cut. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

def shadow (H : Family α) := H.biUnion (fun T => T.powersetCard 2)

theorem mem_shadow : U ∈ shadow H ↔ ∃ T ∈ H, U ⊆ T ∧ U.card = 2 := by
  simp only [shadow,mem_biUnion,mem_powersetCard]

theorem uniform_shadow (F : Family α) : Uniform 2 (shadow F) := by
  intro U u
  obtain ⟨_,_,_,s⟩ := mem_shadow.mp u
  exact s

theorem point_link (p : v ∈ pts H) : (Link v H).Nonempty := by
  obtain ⟨T,t,z⟩ := point_iff.mp p
  exact ⟨T.erase v,at_link.mpr ⟨notMem_erase _ _,by rwa [insert_erase z]⟩⟩

theorem seen_link {x : α} : v ∈ pts (Link x H) ↔ x ≠ v ∧ ∃ T ∈ H, x ∈ T ∧ v ∈ T := by
  constructor
  · intro p
    obtain ⟨U,u,f⟩ := point_iff.mp p
    obtain ⟨a,b⟩ := at_link.mp u
    exact ⟨fun h => a (h.symm ▸ f),_,b,mem_insert_self _ _,mem_insert_of_mem f⟩
  rintro ⟨a,T,t,y,z⟩
  exact point_iff.mpr ⟨T.erase x,at_link.mpr ⟨notMem_erase _ _,by rwa [insert_erase y]⟩,
    mem_erase.mpr ⟨Ne.symm a,z⟩⟩

theorem shadow_links (F : Family α) (v : α) :
    Link v (shadow F) = (pts (Link v F)).image fun x => ({x} : Finset α) := by
  ext E
  constructor
  · intro e
    have one : E.card = 1 := at_link_size (uniform_shadow F) _ e
    obtain ⟨x,rfl⟩ := card_eq_one.mp one
    obtain ⟨z,l⟩ := at_link.mp e
    have n : v ≠ x := fun h => z (mem_singleton.mpr h)
    obtain ⟨T,t,s,_⟩ := mem_shadow.mp l
    exact mem_image.mpr ⟨x,seen_link.mpr ⟨n,T,t,s (mem_insert_self _ _),
      s (mem_insert_of_mem (mem_singleton_self x))⟩,rfl⟩
  intro e
  obtain ⟨x,h,rfl⟩ := mem_image.mp e
  obtain ⟨n,T,t,a,b⟩ := seen_link.mp h
  have z : v ∉ ({x} : Finset α) := fun c => n (mem_singleton.mp c)
  exact at_link.mpr ⟨z,mem_shadow.mpr ⟨T,t,insert_subset a (singleton_subset_iff.mpr b),
    by rw [card_insert_of_notMem z,card_singleton]⟩⟩

theorem shadow_order (sz : Uniform 3 H) : pts (shadow H) = pts H := by
  ext v
  constructor
  · intro p
    obtain ⟨U,u,q⟩ := point_iff.mp p
    obtain ⟨T,t,s,_⟩ := mem_shadow.mp u
    exact point_iff.mpr ⟨T,t,s q⟩
  intro p
  obtain ⟨U,u⟩ := point_link p
  obtain ⟨x,z⟩ := card_pos.mp (show 0 < U.card by rw [at_link_size sz _ u]; decide)
  have ex : ({x} : Finset α) ∈ Link v (shadow H) := by
    rw [shadow_links]
    exact mem_image_of_mem _ (point_iff.mpr ⟨U,u,z⟩)
  exact point_iff.mpr ⟨_,(at_link.mp ex).2,mem_insert_self _ _⟩

theorem degree_eq (F : Family α) (v : α) :
    (Link v (shadow F)).card = (pts (Link v F)).card := by
  rw [shadow_links]
  apply card_image_of_injective
  intro x y h
  simpa only [singleton_inj] using h

def internalEdges (Q : Family α) (A : Finset α) :=
  Q.filter fun P => P ⊆ A ∨ Disjoint P A

theorem shadow_cut (sz : Uniform 3 H) (A : Finset α) :
    tau 2 H ≤ (internalEdges (shadow H) A).card := by
  refine tau_le ⟨_,fun _ h => uniform_shadow _ _ (mem_filter.mp h).1,?_,le_rfl⟩
  intro T x
  obtain ⟨U,u,f,z⟩ := triple_split (sz T x) A
  refine ⟨U,mem_filter.mpr ⟨mem_shadow.mpr ⟨T,x,f,u⟩,?_⟩,f⟩
  exact z.imp_right fun h => disjoint_left.mpr fun _ w => (mem_sdiff.mp (h w)).2


end Sauer.Links
