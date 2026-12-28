/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Matching

/-!
# The nonisolated vertices of a matching are interchangeable
-/

@[expose] public section

namespace Arxiv.«2612.03591».Matchings

open Finset

open Equiv

variable {α : Type*} [DecidableEq α] {A : Finset α} {x y : α} {p : α → α}

theorem exchange (ok : Pairs A p) (hx : x ∈ A) (hy : y ∈ A)
    (nx : p x ≠ x) (ny : p y ≠ y) :
    ∃ q, Pairs A q ∧ q x = y ∧ ∀ z, q (p z) = p (q z) := by
  have inv := ok.1
  by_cases across : p x = y
  · exact ⟨p,ok,across,fun _ => rfl⟩
  have back : p y ≠ x := by
    intro h
    apply across
    rw [← h,inv]
  let q := fun z => swap (p x) (p y) (swap x y z)
  have left : q x = y := by
    rw [show q x = swap (p x) (p y) (swap x y x) from rfl,swap_apply_left]
    exact swap_apply_of_ne_of_ne (Ne.symm across) ny.symm
  have right : q y = x := by
    rw [show q y = swap (p x) (p y) (swap x y y) from rfl,swap_apply_right]
    exact swap_apply_of_ne_of_ne nx.symm back.symm
  have l : q (p x) = p y := by
    unfold q
    rw [swap_apply_of_ne_of_ne nx across,swap_apply_left]
  have r : q (p y) = p x := by
    unfold q
    rw [swap_apply_of_ne_of_ne back ny,swap_apply_right]
  have other {z : α} (a : z ≠ x) (b : z ≠ y) (c : z ≠ p x) (d : z ≠ p y) :
      q z = z := by
    unfold q
    rw [swap_apply_of_ne_of_ne a b,swap_apply_of_ne_of_ne c d]
  refine ⟨q,⟨?_,fun _ h => stay_swap (ok.2 _ hx) (ok.2 _ hy) (stay_swap hx hy h)⟩,left,?_⟩
  · intro z
    by_cases a : z = x
    · rw [a,left,right]
    by_cases b : z = y
    · rw [b,right,left]
    by_cases c : z = p x
    · rw [c,l,r]
    by_cases d : z = p y
    · rw [d,r,l]
    rw [other a b c d,other a b c d]
  intro z
  by_cases a : z = x
  · rw [a,left,l]
  by_cases b : z = y
  · rw [b,right,r]
  by_cases c : z = p x
  · rw [c,inv,l,left,inv]
  by_cases d : z = p y
  · rw [d,inv,r,right,inv]
  rw [other a b c d]
  exact other (by intro h; exact c (inv.injective (h.trans (inv x).symm)))
    (by intro h; exact d (inv.injective (h.trans (inv y).symm)))
    (inv.injective.ne a) (inv.injective.ne b)

#print axioms exchange

end Arxiv.«2612.03591».Matchings
