import Projection

/- Alternatives at a row and their common removed or common added point. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

def alts (F M : Family α) (U : Finset α) := by
  classical
  exact F.filter (fun P => Private M F U P)

theorem is_alt : P ∈ alts F M U ↔ Private M F U P := by
  classical
  simp only [alts,mem_filter]
  exact ⟨And.right,fun p => ⟨p.mem,p⟩⟩

def book (F M : Family α) (U : Finset α) : ℕ :=
  if 3 ≤ (alts F M U).card ∧ (marks M F U).card ≤ 1 then 1 else 0

def several (F M : Family α) (U : Finset α) : ℕ :=
  if 2 ≤ (alts F M U).card ∧ book F M U = 0 then 1 else 0

def books (F M : Family α) := ∑ U ∈ M, book F M U
def others (F M : Family α) := ∑ U ∈ M, several F M U

def block (v : α) (F M : Family α) (U : Finset α) :=
  if v ∈ U then ∅ else Link v (alts F M U)

theorem in_block : T ∈ block v F M U ↔
    v ∉ U ∧ v ∉ T ∧ Private M F U (insert v T) := by
  by_cases z : v ∈ U <;> simp [block,z,at_link,is_alt]

theorem block_size (sz : Uniform 4 F) : Uniform 3 (block v F M U) := by
  intro T t
  obtain ⟨_,o,p⟩ := in_block.mp t
  have := sz _ p.mem
  rw [card_insert_of_notMem o] at this
  omega

theorem private_swap (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M)
    (p : Private M F U P) :
    ∃ a ∈ marks M F U, a ∉ P ∧ ∃ x ∈ P, x ∉ U ∧ P = insert x (U.erase a) := by
  have e := (sz _ (m.1 u)).trans (sz _ p.mem).symm
  have ne : U ≠ P := fun e => p.out (e ▸ u)
  obtain ⟨a,au,ap⟩ := vanish e ne
  obtain ⟨x,xp,xu⟩ := vanish e.symm (Ne.symm ne)
  refine ⟨a,marked.mpr ⟨au,_,p,ap⟩,ap,x,xp,xu,?_⟩
  apply Eq.symm
  apply eq_of_subset_of_card_le (insert_subset xp (p.hit.side au ap))
  rw [card_insert_of_notMem (fun y => xu (mem_of_mem_erase y)),card_erase_of_mem au]
  have := card_pos.mpr (show U.Nonempty from ⟨a,au⟩)
  omega

theorem top_point (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M)
    (large : 2 ≤ (marks M F U).card) :
    ∃ v ∈ pts F, v ∉ U ∧ ∀ P, Private M F U P → v ∈ P := by
  obtain ⟨a,h⟩ := card_pos.mp (show 0 < (marks M F U).card by omega)
  obtain ⟨au,Q,q,aq⟩ := marked.mp h
  obtain ⟨_,_,_,v,vq,vu,_⟩ := private_swap m sz u q
  refine ⟨v,point_iff.mpr ⟨_,q.mem,vq⟩,vu,?_⟩
  intro P p
  by_cases ap : a ∈ P
  · obtain ⟨x,xm,xp,_⟩ := private_swap m sz u p
    have xu := (marked.mp xm).1
    have xq := q.hit.keep au aq xu (fun e => xp (e ▸ ap))
    exact p.share m u q xu xp xq vq vu
  rwa [p.unique m u q sz large au ap aq]

theorem top_count (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M)
    (large : 2 ≤ (marks M F U).card) : (alts F M U).card ≤ 4 := by
  obtain ⟨a,h⟩ := card_pos.mp (show 0 < U.card by rw [sz _ (m.1 u)];decide)
  let : Nonempty α := ⟨a⟩
  have ex : ∀ P ∈ alts F M U, ∃ x ∈ U, x ∉ P := by
    intro P p
    obtain ⟨x,xm,xp,_⟩ := private_swap m sz u (is_alt.mp p)
    exact ⟨x,mark_sub xm,xp⟩
  choose! f h n using ex
  rw [←sz U (m.1 u)]
  apply card_le_card_of_injOn f (fun _ z => h _ z)
  intro P p Q q e
  exact (is_alt.mp p).unique m u (is_alt.mp q) sz large (h _ p) (n _ p) (e.symm ▸ n _ q)

theorem spine (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M)
    (few : (marks M F U).card ≤ 1) (a : α) (ha : a ∈ marks M F U) (p : Private M F U P) :
    ∃ v ∈ P, v ∉ U ∧ P = insert v (U.erase a) := by
  obtain ⟨x,xm,_,ex⟩ := private_swap m sz u p
  rwa [←card_le_one.mp few x xm a ha]

theorem spine_inj (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M)
    (few : (marks M F U).card ≤ 1) : (alts F M U).card ≤ (pts F).card - 4 := by
  obtain ⟨a,h⟩ := card_pos.mp (show 0 < U.card by rw [sz _ (m.1 u)];decide)
  let : Nonempty α := ⟨a⟩
  have ex : ∀ P ∈ alts F M U, ∃ x ∈ pts F \ U, ∃ c ∈ marks M F U, P = insert x (U.erase c) := by
    intro P h
    have p := is_alt.mp h
    obtain ⟨c,cm,_,x,xp,xu,e⟩ := private_swap m sz u p
    exact ⟨x,mem_sdiff.mpr ⟨point_iff.mpr ⟨_,p.mem,xp⟩,xu⟩,c,cm,e⟩
  choose! f ff c cc eq using ex
  have sub : U ⊆ pts F := fun _ h => point_iff.mpr ⟨_,m.1 u,h⟩
  rw [←sz U (m.1 u),←card_sdiff_of_subset sub]
  apply card_le_card_of_injOn f (fun _ z => ff _ z)
  intro P p Q q e
  have eqp := eq P p
  rw [e,card_le_one.mp few _ (cc _ p) _ (cc _ q)] at eqp
  exact eqp.trans (eq Q q).symm

end Sauer.Links
