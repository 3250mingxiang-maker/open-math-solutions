/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Frame

/-!
# Addition and multiplication with no carry between adjacent blocks
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

variable {m n x y a b e i j k r : ℕ}

theorem frame_sum (j : ℕ) (small : ∀ i, frame i x + frame i y < 2^288) :
    frame j (x+y) = frame j x + frame j y := by
  induction j generalizing x y with
  | zero =>
    have h := small 0
    simp only [frame_first] at h ⊢
    rw [Nat.add_mod,Nat.mod_eq_of_lt h]
  | succ j ih =>
    have h := small 0
    simp only [frame_first] at h
    have high : (x+y) >>> 288 = (x >>> 288)+(y >>> 288) := by
      simp only [Nat.shiftRight_eq_div_pow]
      omega
    rw [frame_next,high,frame_next,frame_next]
    exact ih fun i => by simpa only [frame_next] using small (i+1)

theorem frame_times (j : ℕ) (small : ∀ i, frame i x * a < 2^288) :
    frame j (x*a) = frame j x * a := by
  induction j generalizing x with
  | zero =>
    have h := small 0
    simp only [frame_first] at h ⊢
    rw [← Nat.mod_mul_mod,Nat.mod_eq_of_lt h]
  | succ j ih =>
    have h := small 0
    simp only [frame_first] at h
    have high : (x*a) >>> 288 = (x >>> 288)*a := by
      simp only [Nat.shiftRight_eq_div_pow]
      conv => lhs; rw [← Nat.mod_add_div x (2^288)]
      rw [add_mul,mul_assoc,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt h,zero_add]
    rw [frame_next,high,frame_next]
    exact ih fun i => by simpa only [frame_next] using small (i+1)

theorem frame_shl (j : ℕ) (small : ∀ i, frame i x * 2^r < 2^288) :
    frame j (x <<< r) = frame j x <<< r := by
  simp only [Nat.shiftLeft_eq]
  exact frame_times j small

theorem frame_shr_mask (j : ℕ) (fit : r+k ≤ 288) (mask : frame j e < 2^k) :
    frame j ((x >>> r) &&& e) = (frame j x >>> r) &&& frame j e := by
  rw [frame_and]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_and]
  by_cases hi : i < k
  · rw [bit_in j (x >>> r) (by omega),Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      bit_in j x (show r+i < 288 by omega),show r+(288*j+i) = 288*j+(r+i) by omega]
  have off := Nat.testBit_lt_two_pow (x := frame j e) (i := i)
    (mask.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [off]

theorem frame_down (j d x : ℕ) : frame j (x >>> (288*d)) = frame (d+j) x := by
  unfold frame
  rw [Nat.mul_add,Nat.shiftRight_add]

theorem frame_up (j d x : ℕ) : frame (d+j) (x <<< (288*d)) = frame j x := by
  rw [← frame_down,Nat.shiftLeft_shiftRight]

theorem frame_before (small : j < k) (x : ℕ) : frame j (x <<< (288*k)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [frame_bit,Nat.testBit_shiftLeft]
  by_cases h : i < 288
  · simp [show 288*j+i < 288*k by omega]
  simp [h]

#print axioms frame_sum
#print axioms frame_times
#print axioms frame_shl
#print axioms frame_shr_mask
#print axioms frame_down
#print axioms frame_up
#print axioms frame_before

end Arxiv.«2612.03591».Exhaust.Batch
