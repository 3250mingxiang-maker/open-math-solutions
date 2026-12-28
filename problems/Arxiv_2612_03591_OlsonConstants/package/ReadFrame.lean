/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Stripes

/-!
# Extracting a field simultaneously from each block
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

def field (r n x : ℕ) := (x >>> r) &&& lowOnes n
def readAt (m r n x : ℕ) := (x >>> r) &&& (stripe m * lowOnes n)

variable {m n x y a b e i j k r : ℕ}

theorem field_lt (r n x : ℕ) : field r n x < 2^n :=
  Nat.lt_of_le_of_lt Nat.and_le_right (ones_bound n)

theorem field_bit (r n x i : ℕ) :
    (field r n x).testBit i = (x.testBit (r+i) && decide (i < n)) := by
  rw [field,Nat.testBit_and,Nat.testBit_shiftRight,ones_bit]

theorem field_zero (r n : ℕ) : field r n 0 = 0 := by simp [field]

theorem field_mod (r n x : ℕ) : field r n x = x / 2^r % 2^n := by
  rw [field,ones_mod,Nat.shiftRight_eq_div_pow]

theorem read_lt (m j r n x : ℕ) (cap : n ≤ 288) :
    frame j (readAt m r n x) < 2^n := by
  rw [readAt,frame_and]
  exact Nat.and_le_right.trans_lt (frame_repeat_lt j m cap (ones_bound _))

theorem read_frame (x : ℕ) (cap : r+n ≤ 288) (step : j < m) :
    frame j (readAt m r n x) = field r n (frame j x) := by
  rw [readAt,frame_shr_mask j cap (frame_repeat_lt j m (by omega) (ones_bound n)),
    frame_same step ((ones_bound n).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  rfl

theorem read_after (x r : ℕ) (cap : n ≤ 288) (late : m ≤ j) :
    frame j (readAt m r n x) = 0 := by
  rw [readAt,frame_and,frame_repeat j m ((ones_bound n).trans_le
    (Nat.pow_le_pow_right (by decide) cap)),ite_eq_right (not_lt.mpr late),Nat.and_zero]

theorem masked_add (m r n x b : ℕ) (cap : n ≤ 280) (size : b < 2^280) (j : ℕ) :
    frame j (readAt m r n x + stripe m * b) =
      frame j (readAt m r n x) + frame j (stripe m * b) := by
  apply frame_sum
  intro i
  have := (read_lt m i r n x (by omega)).trans_le (Nat.pow_le_pow_right
    (by decide : 0 < 2) cap)
  have := frame_repeat_lt i m (by decide) size
  omega

#print axioms field_lt
#print axioms field_bit
#print axioms field_zero
#print axioms field_mod
#print axioms read_lt
#print axioms read_frame
#print axioms read_after
#print axioms masked_add

end Arxiv.«2612.03591».Exhaust.Batch
