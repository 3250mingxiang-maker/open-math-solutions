/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ByteProduct
public import ReadFrame

/-!
# Computing all support sizes in a single array
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

def counts (m x : ℕ) : ℕ :=
  let a := pairedBits (stripe m * repeated 85 16) 1 x
  let b := pairedBits (stripe m * repeated 51 16) 2 a
  let v := pairedBits (stripe m * repeated 15 16) 4 b
  readAt m 120 8 (v * byteUnits)

variable {m n x y a b e i j k r : ℕ}

theorem frame_pair (r x : ℕ) (cap : r ≤ 128) (fit : a < 2^128) (step : j < m) :
    frame j (pairedBits (stripe m * a) r x) = pairedBits a r (frame j x) := by
  unfold pairedBits
  rw [frame_sum]
  · rw [frame_and,frame_shr_mask j (show r+128 ≤ 288 by omega)
      (frame_repeat_lt j m (by decide) fit),frame_same step (by omega)]
  intro i
  rw [frame_and,frame_and]
  have h := frame_repeat_lt i m (by decide) fit
  have l : frame i x &&& frame i (stripe m * a) < 2^128 := Nat.and_le_right.trans_lt h
  have t : frame i (x >>> r) &&& frame i (stripe m * a) < 2^128 :=
    Nat.and_le_right.trans_lt h
  omega

theorem pair_room (m r x : ℕ) (fit : a < 2^128) (i : ℕ) :
    frame i (pairedBits (stripe m * a) r x) < 2^129 := by
  unfold pairedBits
  have small (i z : ℕ) : frame i (z &&& (stripe m * a)) < 2^128 := by
    rw [frame_and]
    exact Nat.and_le_right.trans_lt (frame_repeat_lt i m (by decide) fit)
  rw [frame_sum]
  · have := small i x
    have := small i (x >>> r)
    omega
  intro j
  have := small j x
  have := small j (x >>> r)
  omega

theorem frame_counts (x : ℕ) (step : j < m) :
    frame j (counts m x) = countBits (frame j x) 128 := by
  unfold counts
  dsimp only
  rw [read_frame _ (by decide) step,frame_times]
  · rw [frame_pair _ _ (by decide) (by decide) step,
        frame_pair _ _ (by decide) (by decide) step,
        frame_pair _ _ (by decide) (by decide) step]
    exact byte_product _
  intro i
  apply lt_of_le_of_lt (Nat.mul_le_mul (pair_room m _ _ (by decide) i).le
    (show byteUnits ≤ 2^128 by decide))
  decide

theorem counts_lt (m j x : ℕ) : frame j (counts m x) < 256 :=
  read_lt m j 120 8 _ (by decide)

#print axioms frame_pair
#print axioms pair_room
#print axioms frame_counts
#print axioms counts_lt

end Arxiv.«2612.03591».Exhaust.Batch
