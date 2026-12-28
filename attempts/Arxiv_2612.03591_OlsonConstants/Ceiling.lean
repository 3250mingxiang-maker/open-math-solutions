/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import FifthSupport

/-!
# Integer implementation of the word length loss
-/

@[expose] public section

namespace Arxiv.«2612.03591».Tariffs

open Finset Support Moment Growth

variable {b x v d j t c : ℕ}

/-- For positive denominator this is the upward rounding of the quotient. -/
def roundup (x d : ℕ) : ℕ := (x+d-1)/d

def intercept2 (x v j : ℕ) : ℕ := 2 + 2*j*x + v*j*(j-1)

def minimumCharge (x v j : ℕ) : ℕ :=
  roundup (intercept2 x v j) (2*(j+1)*(j+1))

def currentCharge (b x v j : ℕ) : ℕ :=
  let M := intercept2 x v j
  if 2*(j+1)*b < M then minimumCharge x v j
  else roundup (2*b*b) (4*(j+1)*b-M)

def stepCharge (b x v : ℕ) : ℕ :=
  let j := roundup (2*b-x) v
  let a := min (currentCharge b x v j) (minimumCharge x v (j+1))
  max a (if 2*b ≤ x then Fifth.charge x b else 0)

theorem roundup_iff (hd : 0 < d) : roundup x d ≤ t ↔ x ≤ t*d := by
  rw [roundup,Nat.div_le_iff_le_mul_add_pred hd,mul_comm d]
  omega

theorem scaled_round (hd : 0 < d) (r s : ℝ) (hx : 2*r = x) (he : 2*s = d)
    (bound : r / s ≤ t) : roundup x d ≤ t := by
  have hs : 0 < s := by
    have : 0 < (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [roundup_iff hd]
  have hi : (x : ℝ) ≤ (t : ℝ)*d := by
    rw [← hx,← he]
    nlinarith [(div_le_iff₀ hs).mp bound]
  exact_mod_cast hi

theorem rounded_index (pos : 0 < v) :
    ⌈(2*(b : ℝ)-x)/v⌉₊ = roundup (2*b-x) v := by
  have both (d : ℕ) : ⌈(2*(b : ℝ)-x)/v⌉₊ ≤ d ↔ roundup (2*b-x) v ≤ d := by
    rw [Nat.ceil_le,div_le_iff₀ (show 0 < (v : ℝ) by exact_mod_cast pos),
      sub_le_iff_le_add,roundup_iff pos,Nat.sub_le_iff_le_add]
    norm_cast
  exact le_antisymm ((both _).mpr le_rfl) ((both _).mp le_rfl)

theorem twice_intercept (x v j : ℕ) :
    2*intercept x v j = intercept2 x v j := by
  unfold intercept intercept2
  cases j with
  | zero => norm_num
  | succ j =>
    rw [Nat.succ_sub_one]
    push_cast
    ring

theorem minimum_le (le : pieceMin x v j ≤ d) : minimumCharge x v j ≤ d := by
  exact scaled_round (by positivity) _ _ (twice_intercept x v j)
    (by push_cast; ring) le

theorem current_le (hb : 0 < b)
    (le : (if (j+1 : ℝ)*b < intercept x v j then pieceMin x v j
           else (b : ℝ)^2/(2*(j+1 : ℝ)*b-intercept x v j)) ≤ d) :
    currentCharge b x v j ≤ d := by
  have step : (j+1 : ℝ)*b < intercept x v j ↔ 2*(j+1)*b < intercept2 x v j := by
    rw [← mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2),twice_intercept,← mul_assoc]
    norm_cast
  simp only [currentCharge]
  by_cases lt : 2*(j+1)*b < intercept2 x v j
  · rw [ite_eq_left lt]
    rw [ite_eq_left (step.mpr lt)] at le
    exact minimum_le le
  rw [ite_eq_right lt]
  rw [ite_eq_right (mt step.mp lt)] at le
  have low : intercept2 x v j < 4*(j+1)*b := by nlinarith
  refine scaled_round (Nat.sub_pos_of_lt low) _ _ ?_ ?_ le
  · push_cast
    ring
  · rw [Nat.cast_sub low.le,← twice_intercept]
    push_cast
    ring

theorem charge_required (hb : 0 < b) (pos : 0 < v) : stepCharge b x v ≤ required b x v := by
  have le : ⌈rate b x v ⌈(2*(b : ℝ)-x)/v⌉₊⌉₊ ≤ required b x v := le_max_left _ _
  rw [rounded_index pos,Nat.ceil_le,rate,min_le_iff] at le
  simp only [stepCharge]
  apply max_le
  · rcases le with first | next
    · exact (min_le_left _ _).trans (current_le hb first)
    · exact (min_le_right _ _).trans (minimum_le next)
  · split
    · exact Fifth.charge_le hb (by assumption)
    · exact Nat.zero_le _

#print axioms roundup_iff
#print axioms scaled_round
#print axioms rounded_index
#print axioms twice_intercept
#print axioms minimum_le
#print axioms current_le
#print axioms charge_required

end Arxiv.«2612.03591».Tariffs
