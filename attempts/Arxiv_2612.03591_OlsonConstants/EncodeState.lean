/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import PackedState

/-!
# The first block records the existing prefix and the target count
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

def encodeState (t a u : ℕ) :=
  (a &&& lowOnes 128) ||| ((u &&& lowOnes 128) <<< 128) ||| ((3*t) <<< 256)

variable {G : Type} [AddCommGroup G] [DecidableEq G] {f : List ℕ} (h : Labels f G)
  {A P : Finset G} {rows : List Row} {m n x y j k z t : ℕ}
  {a u : ℕ}

theorem encoded (size : f.prod ≤ 128) (small : t ≤ 42)
    (state : Accounts h (representative h) P a u) :
    Represents h P t (frame 0 (encodeState t a u)) := by
  have low (i : ℕ) (hi : i < 128) :
      (frame 0 (encodeState t a u)).testBit i = a.testBit i := by
    rw [bit_in 0 _ (by omega)]
    simp [encodeState,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,ones_bit,
      hi,show ¬128 ≤ i by omega,show ¬256 ≤ i by omega]
  have high (i : ℕ) (hi : i < 128) :
      (frame 0 (encodeState t a u)).testBit (128+i) = u.testBit i := by
    rw [bit_in 0 _ (by omega)]
    simp [encodeState,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,ones_bit,
      hi,show ¬256 ≤ 128+i by omega]
  refine ⟨fun v => ?_,fun v => ?_,?_⟩
  · rw [low _ ((h.finite v).trans_le size)]
    exact (state v).1
  · rw [high _ ((h.finite v).trans_le size)]
    exact (state v).2
  apply Nat.eq_of_testBit_eq
  intro i
  rw [field_bit]
  by_cases hi : i < 7
  · rw [bit_in 0 _ (by omega)]
    simp [encodeState,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,ones_bit,
      hi,show ¬256+i < 128 by omega,show ¬256+i-128 < 128 by omega,show 128 ≤ 256+i by omega]
  have h0 : 3*t < 2^7 := by omega
  have empty : (3*t).testBit i = false :=
    Nat.testBit_lt_two_pow (h0.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [hi,empty]

#print axioms encoded

end Arxiv.«2612.03591».Exhaust.Batch
