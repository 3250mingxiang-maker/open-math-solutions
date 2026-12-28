/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Climb

/-!
# Extending an interval when positions can vary inside a row
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] {q : ℕ}
  {p : G →+ ZMod q} {A E S D X Y V T R : Finset G} {f : G → G × ℤ}
  {h L w n m B k j g : ℕ} {l u v t : ℤ}

/-- Every subcollection of X may supply its weight as a shift, even if
the two representations in A use different positions in the same rows. -/
structure FreeShift (p : G →+ ZMod q) (A X : Finset G) (f : G → G × ℤ) (l u : ℤ) : Prop where
  cost : weight A f = l+u+weight X f
  all : ∀ R ⊆ X, Covers p A f (l+weight R f) (u+weight R f)

variable {i a : G}

theorem one_shift (ways : FreeShift p A X f l u) (hi : i ∈ X)
    (small : (f i).2 ≤ u-l+1) :
    FreeShift p A (X.erase i) f l (u+(f i).2) := by
  constructor
  · have eq := weight_insert (notMem_erase i X) f
    rw [insert_erase hi] at eq
    rw [ways.cost,eq]
    omega
  intro R sub v hl hu
  have left := sub.trans (erase_subset _ _)
  by_cases early : v ≤ u+weight R f
  · exact ways.all R left v hl early
  have right := ways.all _ (insert_subset hi left)
  rw [weight_insert (fun h => notMem_erase i X (sub h))] at right
  exact right v (by omega) (by omega)

theorem two_shifts (ways : FreeShift p A X f l u) (hi : i ∈ X) (ha : a ∈ X.erase i)
    (small : (f a).2 ≤ (f i).2+(u-l+1)) :
    FreeShift p A ((X.erase i).erase a) f (l+(f i).2) (u+(f a).2) := by
  constructor
  · have e := weight_insert (notMem_erase i X) f
    have e' := weight_insert (notMem_erase a (X.erase i)) f
    rw [insert_erase hi] at e
    rw [insert_erase ha] at e'
    rw [ways.cost,e,e']
    omega
  intro R sub v hl hu
  have mid := sub.trans (erase_subset _ _)
  have left := mid.trans (erase_subset _ _)
  by_cases early : v ≤ u+weight R f+(f i).2
  · have first := ways.all _ (insert_subset hi left)
    rw [weight_insert (fun h => notMem_erase i X (mid h))] at first
    exact first v (by omega) (by omega)
  have right := ways.all _ (insert_subset (mem_erase.mp ha).2 left)
  rw [weight_insert (fun h => notMem_erase a _ (sub h))] at right
  exact right v (by omega) (by omega)

theorem free_finish [Fintype G] {X : Finset G} {w : ℕ} {u : ℤ} (box : Strip p A E f h L) (left : X ⊆ E)
    (ways : FreeShift p A X f l u) (width : (w : ℤ) ≤ u-l+1) (le : l ≤ B)
    (avail : L ≤ w ∨ (L-w)*h < X.card) :
    Covers p A f B (weight A f-B) := by
  by_cases empty : X = ∅
  · have h := ways.all ∅ (empty_subset _)
    have eq := ways.cost
    rw [empty] at eq
    have e : weight (∅ : Finset G) f = 0 := by simp [weight]
    rw [e] at h eq
    exact h.restrict (by omega) (by omega)
  have fits : ∃ i ∈ X, (f i).2 ≤ w := by
    by_contra! no
    have cap := strip_slots (b := w) (w := L) box left
      (fun i hi => ⟨no i hi,box.hi i (box.part (left hi))⟩)
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
    rcases avail with high | room
    · rw [Nat.sub_eq_zero_of_le high,zero_mul] at cap
      omega
    omega
  obtain ⟨i,hi,small⟩ := fits
  have step := one_shift ways hi (by omega)
  have low := box.tall i (left hi)
  refine free_finish (w := w+1) box ((erase_subset _ _).trans left) step
    (by omega) le ?_
  rcases avail with high|room
  · exact Or.inl (by omega)
  by_cases done' : L ≤ w+1
  · exact Or.inl done'
  rw [show L-w=L-(w+1)+1 by omega,Nat.succ_mul] at room
  have := box.pos
  exact Or.inr (by rw [card_erase_of_mem hi]; omega)
termination_by X.card
decreasing_by exact card_erase_lt_of_mem hi

#print axioms one_shift
#print axioms two_shifts
#print axioms free_finish

end Arxiv.«2612.03591».Threshold
