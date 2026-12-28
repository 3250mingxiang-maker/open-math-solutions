/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Frame

/-!
# Extracting the sum of sixteen byte counters by a multiplication
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

variable {m n x y a b e i j k r : ℕ}

theorem count_upper (n x : ℕ) : countBits x n ≤ n := by
  induction n with
  | zero => simp [countBits]
  | succ n ih => rw [countBits]; split <;> omega

theorem digit_sum (n a : ℕ) :
    counters (n+1) a ≤ countBits a (8*(n+1)) * 256^n := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero,mul_one,show 8*(0+1) = 8 from rfl]
    have v := small_checks ⟨a%256,Nat.mod_lt _ (by decide)⟩
    change counters 1 (a%256) = countBits (a%256) 8 at v
    have eq := count_step a 0
    rw [show countBits (a >>> 8) 0 = 0 from rfl,add_zero] at eq
    rw [counters_step,v]
    rw [show counters 0 (a >>> 8) = 0 by simp [counters,repeated,pairedBits],mul_zero,add_zero]
    exact eq.ge
  | succ n ih =>
    have v := small_checks ⟨a%256,Nat.mod_lt _ (by decide)⟩
    change counters 1 (a%256) = countBits (a%256) 8 at v
    rw [Nat.mul_succ 8 (n+1),Nat.add_comm _ 8,count_step,counters_step,v,Nat.add_mul]
    apply Nat.add_le_add
    · exact Nat.le_mul_of_pos_right _ (by positivity)
    rw [pow_succ,← mul_assoc,mul_comm 256]
    exact Nat.mul_le_mul_right _ (ih _)

def byteUnits := Nat.div (lowOnes 128) 255

theorem byte_product (a : ℕ) :
    (((counters 16 a * byteUnits) >>> 120) &&& lowOnes 8) = countBits a 128 := by
  have hi := digit_sum 15 a
  have res := counters_mod 16 a
  have small := count_upper 128 a
  change counters 16 a ≤ countBits a 128 * 2^120 at hi
  change counters 16 a % 255 = countBits a 128 % 255 at res
  rw [Nat.mod_eq_of_lt (show countBits a 128 < 255 by omega)] at res
  rw [ones_mod,Nat.shiftRight_eq_div_pow]
  change counters 16 a * 1334440654591915542993625911497130241 / 2^120 % 256 = _
  have h : counters 16 a * 1334440654591915542993625911497130241 / 2^120 =
      countBits a 128 + 256*(counters 16 a / 255) := by omega
  rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

#print axioms count_upper
#print axioms digit_sum
#print axioms byte_product

end Arxiv.«2612.03591».Exhaust.Batch
