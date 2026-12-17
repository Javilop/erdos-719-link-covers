import Nine

/- Neighbourhood reductions. Paying the base of each lifted row covers the row itself. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

theorem in_near (a : M ⊆ F) : M ⊆ near F M :=
  fun T t => near_iff.mpr ⟨a t, T, t,self_touch _⟩

theorem near_apart : Apart M (F \ near F M) :=
  fun U u _ h t => (mem_sdiff.mp h).2 (near_iff.mpr ⟨(mem_sdiff.mp h).1,U,u,t⟩)

theorem loss (sub : M ⊆ F) (pk : Packed M) :
    M.card + nup (F \ near F M) ≤ nup F := by
  obtain ⟨N,n⟩ := pack_exists (F \ near F M)
  have sep := near_apart.mono (Subset.refl M) n.1
  rw [max_nup n,←card_union_of_disjoint sep.disjoint]
  exact nup_ge (union_subset sub (n.1.trans sdiff_subset)) (sep.combine pk n.2.1)

def NoReduction (r : ℕ) (F : Family α) : Prop :=
  ∀ M ⊆ F, Packed M → M.Nonempty → r*M.card < tau r (near F M)

def NoLinkReduction (r : ℕ) (F : Family α) : Prop :=
  ∀ M ⊆ F, Packed M → M.Nonempty → r*M.card < tau r (near F M \ M)

theorem forbid (sz : Uniform (r+1) F) (fail : r*nup F < tau r F)
    (ih : ∀ H ⊆ F, nup H < nup F → Paid r H) : NoReduction r F := by
  intro M sub pk ne
  let R := F \ near F M
  have lu : Uniform (r+1) (near F M) := fun _ h => sz _ (near_sub h)
  have ru : Uniform (r+1) R := fun _ h => sz _ (mem_sdiff.mp h).1
  have l := loss sub pk
  have pos := card_pos.mpr ne
  have rest : nup R < nup F := by unfold R; omega
  have pay := (paid_iff ru).mp (ih R sdiff_subset rest)
  have full : F ⊆ near F M ∪ R := by
    intro T t
    by_cases v : T ∈ near F M
    · exact mem_union_left _ v
    exact mem_union_right _ (mem_sdiff.mpr ⟨t,v⟩)
  have top := tau_join lu ru full
  change M.card + nup R ≤ nup F at l
  have := Nat.mul_le_mul_left r l
  rw [Nat.mul_add] at this
  omega

theorem Bad.rigid (h : Bad F) : NoReduction 3 F := by
  apply forbid h.sz h.fail
  intro H sub lt
  exact h.small _ ⟨sub,fun t => lt.not_ge (nup_mono t)⟩

theorem NoLinkReduction.weak (sz : Uniform (r+1) F) (a : NoLinkReduction r F) :
    NoReduction r F := by
  intro M sub pk ne
  exact (a M sub pk ne).trans_le
    (tau_mono sdiff_subset (fun _ z => sz _ (near_sub z)))

theorem NoReduction.lower (a : NoReduction (r+1) F) (sz : Uniform (r+2) F) (v : α) :
    NoLinkReduction r (Link v F) := by
  intro M sub pk ne
  let P := M.image (insert v)
  have pm : P ⊆ F := image_subset_iff.mpr fun _ x => (at_link.mp (sub x)).2
  have c := a P pm (cone_pack sub pk) (ne.image _)
  have h : Uniform (r+2) (near F P) := fun _ z => sz _ (near_sub z)
  have link : M ⊆ Link v (near F P) := by
    intro U u
    exact at_link.mpr ⟨(at_link.mp (sub u)).1,in_near pm (mem_image_of_mem (insert v) u)⟩
  have s : Link v (near F P) \ M ⊆ near (Link v F) M \ M := by
    intro T t
    obtain ⟨y,z⟩ := mem_sdiff.mp t
    obtain ⟨vt,w⟩ := at_link.mp y
    obtain ⟨f,Y,e,touch⟩ := near_iff.mp w
    obtain ⟨X,x,rfl⟩ := mem_image.mp e
    exact mem_sdiff.mpr ⟨near_iff.mpr ⟨at_link.mpr ⟨vt,f⟩,X,x,
        lower_touch touch (at_link.mp (sub x)).1 vt⟩,z⟩
  have nil : Covers (Residue v (near F P) M) ∅ := by
    intro X x
    obtain ⟨t,n,l⟩ := at_residue.mp x
    obtain ⟨u,Y,y,ct⟩ := near_iff.mp t
    have no : X ∈ Residue v F M := at_residue.mpr ⟨u,n,l⟩
    exact (cone_apart sub (Subset.refl _) Y y X no ct).elim
  obtain ⟨C,u,w,price⟩ := tau_witness (r:=r) (F:=near (Link v F) M \ M)
    (fun _ x => at_link_size sz _ (near_sub (mem_sdiff.mp x).1))
  obtain ⟨B,e,k,l⟩ := combine_cost h link u (fun _ x => w _ (s x))
    (fun _ x => (notMem_empty _ x).elim) nil
  have cost := tau_le ⟨B,e,k,l⟩
  rw [show P.card = M.card from cone_size sub, Nat.add_mul,one_mul] at c
  rw [card_empty] at cost
  omega


end Sauer.Links
