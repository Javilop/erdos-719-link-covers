import Reachable
import ConnectedRows

/- Lemma 5. All active points occur in a maximum packing of greatest support. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

variable {x : α}

def trails (F M : Family α) := by
  classical
  exact M.filter fun U => ∃ a ∈ U, loose F M a

def stayed (F M : Family α) (U : Finset α) := by
  classical
  exact U.filter fun a => ¬loose F M a

theorem on_trail : U ∈ trails F M ↔ U ∈ M ∧ ∃ a ∈ U, loose F M a := by
  classical
  exact mem_filter

theorem has_stayed : x ∈ stayed F M U ↔ x ∈ U ∧ ¬loose F M x := by
  classical
  exact mem_filter

theorem from_loose (h : Failure F) (b : Best F M) (l : loose F M x) (t : T ∈ F) (xt : x ∈ T) :
    (∀ z ∈ T.erase x, multiple M z) ∧ ∃ U ∈ trails F M, T.erase x ⊆ U := by
  obtain ⟨W,r,out⟩ := l
  obtain ⟨U,y,s⟩ := shift_exists (r.best b h.sz) h.sz out t xt
  have rep : ∀ z ∈ T.erase x, multiple M z := by
    intro z j
    obtain ⟨ne,w⟩ := mem_erase.mp j
    exact (r.multi b h.sz).mp (s.repeated (r.best b h.sz) h w ne)
  have incl := s.move.hit.symm.side xt s.move.notU
  have ly : loose F M y := ⟨_,r.next s,(s.step (r.best b h.sz) h.sz).2⟩
  obtain ⟨V,v,a,q⟩ := r.original b h.sz rep ⟨_,s.row,incl,y,s.move.fromU,ly⟩
  exact ⟨rep,V,on_trail.mpr ⟨v,q⟩,a⟩

theorem stay_erase (h : Failure F) (b : Best F M) (t : T ∈ F) (xt : x ∈ T)
    (l : loose F M x) : stayed F M T = T.erase x := by
  ext z
  constructor
  · intro j
    obtain ⟨zt,n⟩ := has_stayed.mp j
    exact mem_erase.mpr ⟨fun e => n (e.symm ▸ l),zt⟩
  intro j
  exact has_stayed.mpr ⟨(mem_erase.mp j).2,not_loose b h.sz ((from_loose h b l t xt).1 z j)⟩

theorem stay_size (h : Failure F) (b : Best F M) (u : U ∈ trails F M) :
    (stayed F M U).card = 2 := by
  obtain ⟨j,x,xu,l⟩ := on_trail.mp u
  rw [stay_erase h b (b.m.1 j) xu l,card_erase_of_mem xu,h.sz _ (b.m.1 j)]

theorem stay_cover (h : Failure F) (b : Best F M) (t : T ∈ F) (xt : x ∈ T)
    (l : loose F M x) : Pays ((trails F M).image (stayed F M)) T := by
  obtain ⟨rep,V,v,a⟩ := from_loose h b l t xt
  have q : T.erase x ⊆ stayed F M V :=
    fun z j => has_stayed.mpr ⟨a j,not_loose b h.sz (rep z j)⟩
  have eq := eq_of_subset_of_card_le q
    (by rw [stay_size h b v,card_erase_of_mem xt,h.sz _ t])
  exact ⟨_,mem_image_of_mem (stayed F M) v,eq ▸ erase_subset x T⟩

theorem spanning (h : Failure F) (b : Best F M) : pts F = pts M := by
  apply Subset.antisymm _ (pts_mono b.m.1)
  intro x w
  by_contra out
  obtain ⟨T,t,xt⟩ := point_iff.mp w
  have lx : loose F M x := ⟨_,Reach.start,out⟩
  obtain ⟨R,r,_⟩ := (from_loose h b lx t xt).2
  have sub : trails F M ⊆ M := fun _ j => (on_trail.mp j).1
  apply h.neighbourhood (sub.trans b.m.1) (fun _ i _ j => b.m.2.1 _ (sub i) _ (sub j))
    ⟨_,r⟩ (C:=(trails F M).image (stayed F M))
  · intro E e
    obtain ⟨U,u,rfl⟩ := mem_image.mp e
    exact stay_size h b u
  · exact card_image_le.trans (by omega)
  intro P p U u j
  obtain ⟨m,y,yu,l⟩ := on_trail.mp u
  by_cases yp : y ∈ P
  · exact stay_cover h b p yp l
  exact ⟨_,mem_image_of_mem (stayed F M) u,by rw [stay_erase h b (b.m.1 m) yu l];exact j.side yu yp⟩

theorem support_bound (h : Failure F) : (pts F).card ≤ 2*nup F+1 := by
  obtain ⟨M,b⟩ := best_exists F
  rw [spanning h b,max_nup b.m]
  exact h.connected_size b.m

end Sauer.Links
