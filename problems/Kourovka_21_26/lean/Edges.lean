import FormalConjecturesUtil

/-!
# Encoding a repeated edge by a full binary tree

The two endpoint bits can be independently flipped, and the endpoints may
be exchanged. A different swap is also allowed at each join of the tree.
-/

namespace SylowEdges

inductive Label where
  | R (i j : Bool)
  | Z (k : Bool)
deriving DecidableEq, Fintype

open Label

def first : Label → Label
  | R i j => R i j
  | Z k => R false k

def second : Label → Label
  | R _ _ => Z false
  | Z k => R true (!k)

def change (x y s : Bool) : Label → Label
  | R i j => if s then R (j ^^ y) (i ^^ x) else R (i ^^ x) (j ^^ y)
  | Z k => Z (k ^^ x ^^ y)

theorem separate (a : Label) : first a ≠ second a := by
  cases a <;> simp [first, second]

theorem no_change (a : Label) : change false false false a = a := by
  cases a <;> simp [change]

set_option maxHeartbeats 600000 in
theorem join_decodes : ∀ (x y s : Bool) (a b : Label),
    (change x y s (first a) = first b ∧ change x y s (second a) = second b) ∨
    (change x y s (first a) = second b ∧ change x y s (second a) = first b) →
    change x y s a = b := by
  decide

/-- A leaf has no move. At an internal node the bit indicates whether the
two children swap. The other entries are moves on the two source subtrees. -/
def Move : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Move n × Move n

def still : (n : ℕ) → Move n
  | 0 => ()
  | n + 1 => (false, still n, still n)

/-- The labels at the leaves are obtained by iterating `first` and `second`.
The same endpoint change is used at every leaf. -/
def carries (f : Label → Label) : (n : ℕ) → Move n → Label → Label → Prop
  | 0, _, a, b => f a = b
  | n + 1, (s, u, v), a, b =>
      if s then
        carries f n u (first a) (second b) ∧ carries f n v (second a) (first b)
      else
        carries f n u (first a) (first b) ∧ carries f n v (second a) (second b)

theorem decode (x y s : Bool) (n : ℕ) (u : Move n) (a b : Label)
    (h : carries (change x y s) n u a b) : change x y s a = b := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih =>
    obtain ⟨z,u,v⟩ := u
    apply join_decodes
    cases z
    · simp only [carries, Bool.false_eq_true, ite_false] at h
      exact Or.inl ⟨ih u _ _ h.1, ih v _ _ h.2⟩
    · simp only [carries, ite_true] at h
      exact Or.inr ⟨ih u _ _ h.1, ih v _ _ h.2⟩

theorem tree_free (n : ℕ) (u : Move n) (a : Label)
    (h : carries (change false false false) n u a a) : u = still n := by
  induction n generalizing a with
  | zero => exact Subsingleton.elim (α := Unit) _ _
  | succ n ih =>
    obtain ⟨z,u,v⟩ := u
    cases z
    · simp only [carries, Bool.false_eq_true, ite_false] at h
      rw [ih u _ h.1, ih v _ h.2]
      rfl
    · simp only [carries, ite_true] at h
      have e := decode _ _ _ _ _ _ _ h.1
      rw [no_change] at e
      exact (separate a e).elim

theorem six_free_orbits (n : ℕ) (u : Move n) (a b : Label) :
    carries (change false false false) n u a b ↔ a = b ∧ u = still n := by
  constructor
  · intro h
    have e := decode _ _ _ _ _ _ _ h
    rw [no_change] at e
    subst b
    exact ⟨rfl, tree_free n u a h⟩
  · rintro ⟨rfl,rfl⟩
    induction n generalizing a with
    | zero => exact no_change a
    | succ n ih =>
      simpa only [still, carries, Bool.false_eq_true, ite_false] using
        And.intro (ih (first a)) (ih (second a))

end SylowEdges

#print axioms SylowEdges.separate
#print axioms SylowEdges.no_change
#print axioms SylowEdges.join_decodes
#print axioms SylowEdges.decode
#print axioms SylowEdges.tree_free
#print axioms SylowEdges.six_free_orbits
