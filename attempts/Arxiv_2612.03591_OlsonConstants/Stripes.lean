/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FrameArithmetic

/-!
# Constant masks and selectors repeated across the blocks
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

def stripe (m : ℕ) : ℕ :=
  Nat.div (lowOnes (Nat.mul 288 m)) (lowOnes 288)

def flags (b : ℕ) : ℕ :=
  Nat.sub (Nat.shiftLeft b 288) b

def repeatedOne : ℕ → ℕ
  | 0 => 0
  | m+1 => 1 + 2^288 * repeatedOne m

variable {m n x y a b e i j k r : ℕ}

theorem stripe_expansion (m : ℕ) :
    lowOnes (288*m) = lowOnes 288 * repeatedOne m := by
  have rule (s : ℕ) : lowOnes s = 2^s-1 := by
    change (1 <<< s)-1 = _
    rw [Nat.one_shiftLeft]
  simp only [rule]
  induction m with
  | zero => simp [repeatedOne]
  | succ m ih =>
    rw [Nat.mul_succ,pow_add,repeatedOne]
    have : 0 < 2^(288*m) := by positivity
    omega

theorem stripe_eq (m : ℕ) : stripe m = repeatedOne m := by
  change lowOnes (288*m) / lowOnes 288 = _
  rw [stripe_expansion,Nat.mul_div_cancel_left _ (by decide)]

theorem frame_stripe (j m : ℕ) : frame j (stripe m) = if j < m then 1 else 0 := by
  rw [stripe_eq]
  induction m generalizing j with
  | zero => simp [repeatedOne,frame_zero]
  | succ m ih =>
    rw [repeatedOne]
    cases j with
    | zero =>
      rw [frame_first,ite_eq_left (Nat.succ_pos _)]
      omega
    | succ j =>
      rw [frame_next,show (1+2^288*repeatedOne m) >>> 288 = repeatedOne m by
        rw [Nat.shiftRight_eq_div_pow]; omega,ih]
      simp

theorem frame_repeat (j m : ℕ) (bound : a < 2^288) :
    frame j (stripe m * a) = if j < m then a else 0 := by
  have small (i : ℕ) : frame i (stripe m) * a < 2^288 := by
    rw [frame_stripe]
    split
    · rwa [one_mul]
    rw [zero_mul]
    positivity
  rw [frame_times j small,frame_stripe]
  split <;> simp

theorem frame_same (step : j < m) (bound : a < 2^288) :
    frame j (stripe m * a) = a := by rw [frame_repeat j m bound,ite_eq_left step]

theorem frame_repeat_lt (j m : ℕ) (cap : r ≤ 288) (bound : a < 2^r) :
    frame j (stripe m * a) < 2^r := by
  rw [frame_repeat j m (bound.trans_le (Nat.pow_le_pow_right (by decide) cap))]
  split
  · exact bound
  positivity

def Selector (m x : ℕ) := ∀ i, frame i x ≤ frame i (stripe m)

theorem masked (m x : ℕ) : Selector m (x &&& stripe m) := by
  intro i
  rw [frame_and]
  exact Nat.and_le_right

theorem flagged (sel : Selector m x) (j : ℕ) :
    frame j (flags x) = if frame j x = 1 then lowOnes 288 else 0 := by
  have bit (i : ℕ) : frame i x = 0 ∨ frame i x = 1 := by
    have := sel i
    rw [frame_stripe] at this
    split at this <;> omega
  have eq : flags x = x*lowOnes 288 := by
    change (x <<< 288)-x = x*((1 <<< 288)-1)
    rw [Nat.one_shiftLeft,Nat.shiftLeft_eq,Nat.mul_sub,Nat.mul_one]
  rw [eq,frame_times j]
  · rcases bit j with h|h <;> simp [h]
  intro i
  rcases bit i with h|h
  · simp [h]
  rw [h,one_mul]
  exact ones_bound _

#print axioms stripe_expansion
#print axioms stripe_eq
#print axioms frame_stripe
#print axioms frame_repeat
#print axioms frame_same
#print axioms frame_repeat_lt
#print axioms masked
#print axioms flagged

end Arxiv.«2612.03591».Exhaust.Batch
