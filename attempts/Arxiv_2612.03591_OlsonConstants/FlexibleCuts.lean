/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Price
public import Sliced

/-!
# Moving a verified pair of height intervals to a larger set size
-/

@[expose] public section

namespace Arxiv.«2612.03591».Threshold

open Finset Support Growth Coverage Bounds

variable {m M h r R j J s t u a b z d w : ℕ} {W : ℤ}

theorem price_overflow (pos : 0 < h) (choice : 4*t+z/h ≤ s)
    (count : (d-1)*h ≤ s*h+w+z) :
    d+4*t ≤ 2*s+1+w := by
  have lo : w ≤ w*h := Nat.le_mul_of_pos_right _ pos
  have he : d-1-(s+w) ≤ z/h := by
    rw [Nat.le_div_iff_mul_le pos,Nat.sub_mul]
    have : (d-1)*h ≤ (s+w)*h+z := by nlinarith
    omega
  omega

theorem moved_pair (pos : 0 < h) (low : r ≤ R) (fit : j ≤ J)
    (many : s*h+z ≤ u*h) (space : r+J+4*t ≤ (s+1)*(u*h-s*h-z)+2*s+1)
    (count : (u+(R-r))*h ≤ s*h+w+z) (height : d ≤ R+j) :
    d+4*t ≤ (s+1)*w+2*s+1 := by
  rw [add_mul] at count
  have le : u*h-s*h-z+(R-r) ≤ w := by
    have := Nat.le_mul_of_pos_right (R-r) pos
    omega
  have gain := Nat.mul_le_mul_left (s+1) le
  rw [mul_add] at gain
  have := Nat.le_mul_of_pos_left (R-r) (show 0 < s+1 by omega)
  omega

theorem price_middle (pos : 0 < h) (start : 4*(h*s)*(h*s)+a*(h-a) ≤ m*m)
    (le : m ≤ M) (half : 2*a ≤ h) (small : b ≤ a) (cheap : Cheap M h b W) :
    2*((s*h : ℕ) : ℤ)*s ≤ W := by
  have step := start.trans (Nat.mul_le_mul le le)
  have bound : 4*((h : ℤ)*s)*(h*s)+(a : ℤ)*(h-a) ≤ (M : ℤ)*M := by
    rw [← Nat.cast_sub (show a ≤ h by omega)]
    exact_mod_cast step
  have hl := mul_nonneg (show 0 ≤ (h : ℤ)-2*b by omega) (Int.natCast_nonneg M)
  have mono := mul_nonneg (show 0 ≤ (a : ℤ)-b by omega)
    (show 0 ≤ (h : ℤ)-a-b by omega)
  apply le_of_mul_le_mul_left _ (show (0 : ℤ) < h by omega)
  push_cast
  unfold Cheap at cheap
  nlinarith

#print axioms price_overflow
#print axioms moved_pair
#print axioms price_middle

end Arxiv.«2612.03591».Threshold
