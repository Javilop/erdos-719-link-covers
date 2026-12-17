import Packing

/- The simultaneous choice lemma, first in an abstract form. Rows may have extra alternatives. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
abbrev Menu (α : Type*) := Finset α → Finset α → Prop
variable {A B : Menu α} {S X : Family α} {a b c d p q r : Finset α}

def Two (P : Finset α → Prop) := ∃ x y, P x ∧ P y ∧ x ≠ y

def Answer (S : Family α) (A : Menu α) :=
  ∃ f : Finset α → Finset α, (∀ a ∈ S, A a (f a)) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬Touch (f a) (f b)

def avoid (A : Menu α) (p : Finset α) : Menu α := fun a q => A a q ∧ ¬Touch p q

def AtMostOne (S : Family α) (A : Menu α) :=
  ∀ a ∈ S, ∀ b ∈ S, ¬Two (A a) → ¬Two (A b) → a = b

def Quiet (S : Family α) (A : Menu α) (a p : Finset α) :=
  ∀ b ∈ S, a ≠ b → ∀ q, A b q → ¬Touch p q

structure ChoiceLaw (S : Family α) (A : Menu α) : Prop where
  single : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ p, A a p → ∀ q q', A b q → A b q' →
    Touch p q → Touch p q' → q = q'
  none : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → a ≠ c → a ≠ d →
    b ≠ c → b ≠ d → c ≠ d → ∀ p q r s, A a p → A b q → A c r → A d s →
    Touch p q → Touch p r → ¬ Touch p s
  double : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
    ∀ p q r q' r', A a p → A b q → A c r → A b q' → A c r' →
    Touch p q → Touch p r → q' ≠ q → r' ≠ r →
    ¬Touch q' r' ∧ ∀ d ∈ S, a ≠ d → b ≠ d → c ≠ d →
      ∀ w w', A d w → A d w' → Touch q' w → Touch r' w' → w = w'

theorem ChoiceLaw.sub (l : ChoiceLaw S A) (s : X ⊆ S) (h : ∀ i j, B i j → A i j) :
    ChoiceLaw X B where
  single i u j v d x p y y' q q' :=
    l.single i (s u) j (s v) d x (h _ _ p) y y' (h _ _ q) (h _ _ q')
  none i u j v k w d z n n' n'' t t' t'' p q r a x y b c :=
    l.none i (s u) j (s v) k (s w) d (s z) n n' n'' t t' t'' p q r a
      (h _ _ x) (h _ _ y) (h _ _ b) (h _ _ c)
  double i u j v k w d e f x y z y' z' p q r q' r' t t' n n' := by
    obtain ⟨a,b⟩ := l.double i (s u) j (s v) k (s w) d e f x y z y' z'
      (h _ _ p) (h _ _ q) (h _ _ r) (h _ _ q') (h _ _ r') t t' n n'
    exact ⟨a,fun D m i' j' k' o o' c c' =>
      b D (s m) i' j' k' o o' (h _ _ c) (h _ _ c')⟩

omit [LinearOrder α] in
theorem Two.another {P : Finset α → Prop} (h : Two P) (x : Finset α) :
    ∃ y, P y ∧ y ≠ x := by
  obtain ⟨y,z,hy,hz,n⟩ := h
  by_cases e : y = x
  · exact ⟨z,hz,Ne.symm (e ▸ n)⟩
  exact ⟨y,hy,e⟩

omit [LinearOrder α] in
theorem escape {P R : Finset α → Prop} (h : Two P)
    (one : ∀ q q', P q → P q' → R q → R q' → q = q') :
    ∃ q, P q ∧ ¬R q := by
  by_contra! deny
  obtain ⟨q,r,hq,hr,n⟩ := h
  exact n (one q r hq hr (deny _ hq) (deny _ hr))

theorem Answer.extend (ok : Answer (S.erase a) (avoid A p)) (ap : A a p) :
    Answer S A := by
  obtain ⟨f,g,h⟩ := ok
  let k := fun i => if i = a then p else f i
  have ka : k a = p := if_pos rfl
  have kn : ∀ i, i ≠ a → k i = f i := fun _ n => if_neg n
  refine ⟨k,?_,?_⟩
  · intro i u
    by_cases e : i = a
    · rwa [e,ka]
    rw [kn i e]
    exact (g i (mem_erase.mpr ⟨e,u⟩)).1
  intro i u j v n
  by_cases e : i = a
  · subst i
    rw [ka,kn _ (Ne.symm n)]
    exact (g _ (mem_erase.mpr ⟨Ne.symm n,v⟩)).2
  rw [kn _ e]
  by_cases d : j = a
  · rw [d,ka]
    exact fun z => (g _ (mem_erase.mpr ⟨e,u⟩)).2 z.symm
  rw [kn _ d]
  exact h _ (mem_erase.mpr ⟨e,u⟩) _ (mem_erase.mpr ⟨d,v⟩) n

theorem single_answer (small : S.card ≤ 1) (ex : ∀ i ∈ S, ∃ q, A i q) : Answer S A := by
  classical
  choose! f h using ex
  exact ⟨f,h,fun i u j v n => (n (card_le_one.mp small i u j v)).elim⟩

end Sauer.Links
