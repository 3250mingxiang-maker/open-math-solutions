/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import VariableWidth

/-!
# Finding either a short term or a pair which doubles the current width
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g z : ℕ} {l u v t : ℤ}

theorem at_width (box : Strip p A E f h L) (sub : X ⊆ E) (dense : L*h < 2*X.card)
    (w : ℕ) :
    (∃ i ∈ X, (f i).2 ≤ (w : ℤ)) ∨ (∃ i ∈ X, ∃ a ∈ X, (f a).2 = (f i).2+w) := by
  by_contra! bad
  have cap := count_shift box sub Subset.rfl (-(w : ℤ)) (by
    intro i hi
    have := box.hi i (box.part (sub hi))
    have := bad.1 i hi
    omega) (by
      intro i hi a ha eq
      exact bad.2 a ha i hi (by omega))
  omega

omit [Fintype G] in
theorem raise_single (box : Strip p A E f h L) {i : G}
    (left : X ⊆ E) (ways : FreeShift p A X f l u) (width : (w : ℤ) ≤ u-l+1)
    (hi : i ∈ X) (small : (f i).2 ≤ (w : ℤ)) :
    ∃ D ⊆ E, X.card = D.card+1 ∧ ∃ v : ℤ, FreeShift p A D f l v ∧
      ((w+1 : ℕ) : ℤ) ≤ v-l+1 := by
  have low := box.tall i (left hi)
  exact ⟨_,(erase_subset i X).trans left,(card_erase_add_one hi).symm,_,
    one_shift ways hi (by omega),by omega⟩

omit [Fintype G] in
theorem raise_pair (box : Strip p A E f h L) {i a : G}
    (left : X ⊆ E) (ways : FreeShift p A X f l u) (width : (w : ℤ) ≤ u-l+1)
    (pos : 1 ≤ w) (hi : i ∈ X) (ha : a ∈ X) (eq : (f a).2 = (f i).2 + w) :
    ∃ D ⊆ E, X.card = D.card+2 ∧ ∃ b v : ℤ, FreeShift p A D f b v ∧
      ((2*w : ℕ) : ℤ) ≤ v-b+1 ∧ b ≤ l+L-w := by
  have fresh : a ∈ X.erase i := mem_erase.mpr ⟨by intro e; rw [e] at eq; omega,ha⟩
  have top := box.hi a (box.part (left ha))
  have := card_erase_add_one hi
  have := card_erase_add_one fresh
  exact ⟨_,(erase_subset a (X.erase i)).trans ((erase_subset _ _).trans left),by omega,_,_,
    two_shifts ways hi fresh (by omega),by omega,by omega⟩

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
theorem keep_room (pos : 0 < h) (large : z ≤ w) (spend : n ≤ X.card+w)
    (initial : w = 1 → n ≤ X.card)
    (room : L ≤ z ∨ z = 1 ∧ 2 ≤ h ∧ (L-1)*h < n ∨ (L-z)*h+z < n) :
    L ≤ w ∨ (L-w)*h < X.card := by
  by_cases done' : L ≤ w
  · exact Or.inl done'
  have less : w-z ≤ (w-z)*h := by simpa using Nat.mul_le_mul_left (w-z) pos
  have eq : L-z = L-w+(w-z) := by omega
  rcases room with top | ⟨one,two,room⟩ | room
  · omega
  · by_cases first : w = 1
    · have := initial first
      rw [first]
      omega
    have := Nat.mul_le_mul_left (w-z) two
    rw [← one,eq,add_mul] at room
    omega
  rw [eq,add_mul] at room
  omega

#print axioms at_width
#print axioms raise_single
#print axioms raise_pair
#print axioms keep_room

end Arxiv.«2612.03591».Threshold
