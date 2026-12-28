/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Trail

/-!
# Tracking the cost still available for restoring deleted terms
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {G : Type} [AddCommGroup G] [DecidableEq G] {A C : Finset G}
  {s v w : ℕ}

def backFee (w k : ℕ) : ℕ := k*k-(w+1)

/-- Every cost strictly below s is permitted on all earlier deletions. -/
structure Room (s : ℕ) (C A : Finset G) : Prop where
  sub : C ⊆ A
  history : ∀ w < s, Trail (backFee w) C A

def nextRoom (s c v : ℕ) := min s ((c-1)*(c-1)-v)

theorem room_self (s : ℕ) (A : Finset G) : Room s A A :=
  ⟨Subset.rfl,fun _ _ => trail_self A⟩

theorem room_erase {x : G} (hx : x ∈ C) (way : Room s C A)
    (upper : (sums C id).card ≤ v) :
    Room (nextRoom s C.card v) (C.erase x) A := by
  refine ⟨(erase_subset _ _).trans way.sub,?_⟩
  intro w hw
  unfold nextRoom at hw
  exact trail_erase hx (way.history w (by omega)) (by unfold backFee; omega)

omit [AddCommGroup G] [DecidableEq G] in
theorem back_room (base : 26 ≤ C.card) {k : ℕ} (le : C.card ≤ k) :
    (backFee (16*C.card) k : ℤ) < (k : ℤ)^2-(16*C.card : ℕ) := by
  have h : 16*C.card+1 ≤ k*k := by
    have := Nat.mul_le_mul_right k (show 26 ≤ k by omega)
    omega
  rw [backFee,Nat.cast_sub h]
  push_cast
  nlinarith

#print axioms room_self
#print axioms room_erase
#print axioms back_room

end Arxiv.«2612.03591».Threshold
