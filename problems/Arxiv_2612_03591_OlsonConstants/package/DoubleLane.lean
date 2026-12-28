/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import ReadFrame

/-!
# Applying one checked translation to both masks in each block
-/

@[expose] public section

namespace Arxiv.«2612.03591».Exhaust.Batch

open Finset Support Growth Orbit

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

def doubled (x : ℕ) := x ||| (x <<< 128)

def laneMask (r : Lane) := ((r.keep >>> r.left) <<< r.left) &&& lowOnes 128

def lanesAt (m a : ℕ) : List Lane → ℕ
  | [] => 0
  | r::rs =>
    (((a >>> r.right) <<< r.left) &&& (stripe m * doubled (laneMask r))) ||| lanesAt m a rs

variable {m n x y a b e i j k r : ℕ}

theorem double_fit (bound : x < 2^128) : doubled x < 2^288 := by
  apply Nat.or_lt_two_pow (by omega)
  rw [Nat.shiftLeft_eq]
  omega

theorem double_bit (bound : x < 2^128) (offset : e = 0 ∨ e = 128) (low : y < 128) :
    (doubled x).testBit (e+y) = x.testBit y := by
  rw [doubled,Nat.testBit_or,Nat.testBit_shiftLeft]
  rcases offset with rfl|rfl
  · simp [show ¬128 ≤ y by omega]
  have off : x.testBit (128+y) = false := Nat.testBit_lt_two_pow
    (bound.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [off]

theorem lane_bit (step : j < m) (offset : e = 0 ∨ e = 128) (low : y < 128) (r : Lane) :
    (stripe m * doubled (laneMask r)).testBit (288*j+(e+y)) =
      ((r.keep >>> r.left) <<< r.left).testBit y := by
  have bound : laneMask r < 2^128 := Nat.and_le_right.trans_lt (ones_bound _)
  rw [← bit_in j _ (by omega),frame_same step (double_fit bound),double_bit bound offset low,
    laneMask,Nat.testBit_and,ones_bit,decide_eq_true low,Bool.and_true]

theorem lanes_bit (step : j < m) (offset : e = 0 ∨ e = 128) (low : y < 128)
    (a : ℕ) (ls : List Lane) :
    (lanesAt m a ls).testBit (288*j+(e+y)) = true ↔
      ∃ x ∈ readers y ls, a.testBit (288*j+(e+x)) = true := by
  induction ls with
  | nil => simp [lanesAt,readers]
  | cons l ls ih =>
    rw [lanesAt,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_and,lane_bit step offset low]
    simp only [Nat.testBit_shiftLeft,Nat.testBit_shiftRight,readers]
    by_cases hl : l.left ≤ y
    · have h₁ : l.left ≤ 288*j+(e+y) := by omega
      have h₂ : l.right+(288*j+(e+y)-l.left) = 288*j+(e+(l.right+(y-l.left))) := by omega
      simp [hl,h₁,h₂]
      by_cases hk : l.keep.testBit y = true <;> simp [hk]
    · simp [hl]

variable {f : List ℕ} {G : Type} [AddCommGroup G] (h : Labels f G)

theorem lane_shift {rs : List Row} (ok : valid f rs = true)
    {s : Row} (hs : s ∈ rs) {v : G} (key : s.tag = h.code v)
    (step : j < m) (cap : f.prod ≤ 128) (offset : e = 0 ∨ e = 128) (x : ℕ) (w : G) :
    (frame j (lanesAt m x s.lanes)).testBit (e+h.code w) =
      (frame j x).testBit (e+h.code (w-v)) := by
  obtain ⟨_,pr⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ (List.mem_range.mpr (h.finite w)))
  have eq := beq_iff_eq.mp (List.all_eq_true.mp pr s hs)
  have low := (h.finite w).trans_le cap
  have other := (h.finite (w-v)).trans_le cap
  apply Bool.eq_iff_iff.mpr
  rw [bit_in j _ (by omega),bit_in j _ (by omega),lanes_bit step offset low,eq,key,h.sub]
  simp

#print axioms double_fit
#print axioms double_bit
#print axioms lane_bit
#print axioms lanes_bit
#print axioms lane_shift

end Arxiv.«2612.03591».Exhaust.Batch
