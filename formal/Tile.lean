import Nine

/- A Boolean test for lists of blocks. Its soundness does not use external code. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links


structure Tile (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n
  d : Fin n

namespace Tile
variable {n : ℕ}
def row (x : Tile n) : Finset (Fin n) := {x.a,x.b,x.c,x.d}
def ordered (x : Tile n) : Bool :=
  x.a.val < x.b.val && x.b.val < x.c.val && x.c.val < x.d.val
def out (u : Fin n) (y : Tile n) : Bool :=
  u.val != y.a.val && u.val != y.b.val && u.val != y.c.val && u.val != y.d.val
def far (x y : Tile n) : Bool :=
  let p := out x.a y
  let q := out x.b y
  let r := out x.c y
  let s := out x.d y
  (p && (q || r || s)) || (q && (r || s)) || (r && s)
def valid : List (Tile n) → Bool
  | [] => true
  | x :: xs => ordered x && xs.all (far x) && valid xs

theorem order_iff (x : Tile n) : x.ordered = true ↔
    x.a < x.b ∧ x.b < x.c ∧ x.c < x.d := by
  simp [ordered,and_assoc]

theorem out_iff (x : Fin n) (y : Tile n) : out x y = true ↔ x ∉ y.row := by
  simp [out,row,Fin.ext_iff,and_assoc]

theorem card_row (x : Tile n) (hx : x.ordered) : x.row.card = 4 := by
  obtain ⟨a,b,c⟩ := (order_iff x).mp hx
  simp [row,card_insert_of_notMem,ne_of_lt a,ne_of_lt b,ne_of_lt c,
    ne_of_lt (a.trans b),ne_of_lt (b.trans c),ne_of_lt (a.trans (b.trans c))]

theorem far_apart (x y : Tile n) (hx : x.ordered) (z : x.far y) :
    ¬ Touch x.row y.row := by
  intro t
  obtain ⟨a,b,c⟩ := (order_iff x).mp hx
  simp only [far,Bool.or_eq_true,Bool.and_eq_true,out_iff] at z
  have r : x.a ∈ x.row := by simp [row]
  have s : x.b ∈ x.row := by simp [row]
  have w : x.c ∈ x.row := by simp [row]
  have u : x.d ∈ x.row := by simp [row]
  rcases z with ((⟨p,(q|q)|q⟩|⟨p,q|q⟩)|⟨p,q⟩)
  · exact (ne_of_lt a) (t.unique r p s q)
  · exact (ne_of_lt (a.trans b)) (t.unique r p w q)
  · exact (ne_of_lt (a.trans (b.trans c))) (t.unique r p u q)
  · exact (ne_of_lt b) (t.unique s p w q)
  · exact (ne_of_lt (b.trans c)) (t.unique s p u q)
  · exact (ne_of_lt c) (t.unique w p u q)

def family (xs : List (Tile n)) : Family (Fin n) := (xs.map row).toFinset

theorem sound (xs : List (Tile n)) (v : valid xs) :
    (family xs).card = xs.length ∧ Uniform 4 (family xs) ∧ Packed (family xs) := by
  induction xs with
  | nil => simp [family,Uniform,Packed]
  | cons x xs ih =>
    simp only [valid,Bool.and_eq_true,List.all_eq_true] at v
    obtain ⟨⟨ord,g⟩,s⟩ := v
    obtain ⟨ct,h,p⟩ := ih s
    have sep : ∀ Y ∈ family xs, ¬ Touch x.row Y := by
      intro Y y
      obtain ⟨z,u,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp y)
      exact x.far_apart z ord (g z u)
    have fresh : x.row ∉ family xs := fun u => sep _ u (self_touch _)
    rw [show family (x::xs) = insert x.row (family xs) by simp [family]]
    refine ⟨by rw [card_insert_of_notMem fresh,ct,List.length_cons], ?_, p.add (fun _ z w => sep _ z w.symm)⟩
    intro Y y
    rcases mem_insert.mp y with rfl|a
    · exact x.card_row ord
    · exact h _ a

end Tile


end Sauer.Links
