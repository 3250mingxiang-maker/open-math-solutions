/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ClosedChunks

/-!
# Fixed width blocks for simultaneous subset-sum searches
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

/-- The low 128 bits are a support mask, followed by 128 bits for
unique sums. Seven bits record three times the number still needed.
The remaining bits are available during reordering. -/
def frame (j x : ℕ) : ℕ := (x >>> (288*j)) % 2^288

def lowOnes (n : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 n) 1

variable {m n x y a b e i j k r : ℕ}

theorem frame_bit (j x i : ℕ) :
    (frame j x).testBit i = (decide (i < 288) && x.testBit (288*j+i)) := by
  rw [frame,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem bit_in (j x : ℕ) (lt : i < 288) :
    (frame j x).testBit i = x.testBit (288*j+i) := by
  rw [frame_bit,decide_eq_true lt,Bool.true_and]

theorem frame_lt (j x : ℕ) : frame j x < 2^288 :=
  Nat.mod_lt _ (by decide)

theorem frame_zero (j : ℕ) : frame j 0 = 0 := by simp [frame]

theorem frame_first (x : ℕ) : frame 0 x = x % 2^288 := by simp [frame]

theorem frame_next (j x : ℕ) : frame (j+1) x = frame j (x >>> 288) := by
  simp only [frame,Nat.shiftRight_add,Nat.mul_add,Nat.mul_one,Nat.add_comm]

theorem frame_and (j x y : ℕ) : frame j (x &&& y) = frame j x &&& frame j y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [frame_bit,Nat.testBit_and]
  cases decide (i < 288) <;> rfl

theorem frame_or (j x y : ℕ) : frame j (x ||| y) = frame j x ||| frame j y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [frame_bit,Nat.testBit_or]
  cases decide (i < 288) <;> rfl

theorem frame_xor (j x y : ℕ) : frame j (x ^^^ y) = frame j x ^^^ frame j y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [frame_bit,Nat.testBit_xor]
  cases decide (i < 288) <;> rfl

theorem ones_bit (n i : ℕ) : (lowOnes n).testBit i = decide (i < n) :=
  Packed.top_bit n i

theorem ones_bound (n : ℕ) : lowOnes n < 2^n := by
  change (1 <<< n)-1 < 2^n
  rw [Nat.one_shiftLeft]
  exact Nat.sub_lt (by positivity) (by decide)

theorem ones_mod (n x : ℕ) : x &&& lowOnes n = x % 2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,ones_bit,Nat.testBit_mod_two_pow,Bool.and_comm]

theorem ones_self (bound : x < 2^n) : x &&& lowOnes n = x := by
  rw [ones_mod,Nat.mod_eq_of_lt bound]

#print axioms frame_bit
#print axioms bit_in
#print axioms frame_lt
#print axioms frame_zero
#print axioms frame_first
#print axioms frame_next
#print axioms frame_and
#print axioms frame_or
#print axioms frame_xor
#print axioms ones_bit
#print axioms ones_bound
#print axioms ones_mod
#print axioms ones_self

end Arxiv.«2612.03591».Exhaust.Batch
