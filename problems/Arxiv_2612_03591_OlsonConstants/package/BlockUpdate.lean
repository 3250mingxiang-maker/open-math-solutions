/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import DoubleLane
public import PackedState

/-!
# Updating the masks and decrementing the number still needed
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

def lowered (z : ℕ) := (field 256 7 z + 125) &&& lowOnes 7

def appended (z w : ℕ) :=
  let affected := field 0 128 (z ^^^ w)
  let mask := lowOnes 128 ||| (affected <<< 128)
  ((z ||| w) &&& mask) ||| (lowered z <<< 256)

def update (m x y : ℕ) :=
  let less := (readAt m 256 7 x + stripe m * 125) &&& (stripe m * lowOnes 7)
  let diff := readAt m 0 128 (x ^^^ y)
  let mask := (stripe m * lowOnes 128) ||| (diff <<< 128)
  ((x ||| y) &&& mask) ||| (less <<< 256)

variable {m n x y a b e i j k r : ℕ}

theorem update_frame (x y : ℕ) (step : j < m) :
    frame j (update m x y) = appended (frame j x) (frame j y) := by
  unfold update appended lowered
  dsimp only
  rw [frame_or,frame_and,frame_or,frame_or,frame_same step (by decide),frame_shl]
  · rw [read_frame _ (by decide) step,frame_xor,frame_shl]
    · rw [frame_and,masked_add _ _ _ _ _ (by decide) (by decide),frame_same step (by decide),
        frame_same step (by decide),read_frame _ (by decide) step]
    intro i
    rw [frame_and]
    have low : frame i (readAt m 256 7 x + stripe m * 125) &&&
        frame i (stripe m * lowOnes 7) < 2^7 :=
      Nat.and_le_right.trans_lt (frame_repeat_lt i m (by decide) (ones_bound _))
    omega
  intro i
  have := read_lt m i 0 128 (x ^^^ y) (by decide)
  omega

theorem append_support (x y : ℕ) (low : i < 128) :
    (appended x y).testBit i = (x.testBit i || y.testBit i) := by
  simp [appended,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,ones_bit,
    low,show ¬256 ≤ i by omega]

theorem append_unique (x y : ℕ) (low : i < 128) :
    (appended x y).testBit (128+i) = ((x.testBit (128+i) || y.testBit (128+i)) &&
      (x.testBit i ^^ y.testBit i)) := by
  simp [appended,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,ones_bit,
    show ¬256 ≤ 128+i by omega,field_bit,Nat.testBit_xor,low]

theorem append_left {t : ℕ} (left : field 256 7 x = 3*(t+1)) (y : ℕ) :
    field 256 7 (appended x y) = 3*t := by
  have count : lowered x = 3*t := by
    have := field_lt 256 7 x
    rw [lowered,left,ones_mod]
    omega
  rw [← count]
  apply Nat.eq_of_testBit_eq
  intro i
  have small : lowered x < 2^7 := Nat.and_le_right.trans_lt (ones_bound _)
  rw [field_bit]
  by_cases lt : i < 7
  · simp [appended,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,ones_bit,field_bit,lt]
    omega
  have off : (lowered x).testBit i = false := Nat.testBit_lt_two_pow
    (small.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [off,lt]

#print axioms update_frame
#print axioms append_support
#print axioms append_unique
#print axioms append_left

end Arxiv.«2612.03591».Exhaust.Batch
